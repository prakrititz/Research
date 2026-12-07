"""The L_spec loop in the ``split`` workflow (a selector call chooses the law, an applier call writes it), with scripted
stand-ins for the models (no network)."""
import json

import pytest

from benchmarks.datasets.lean_taskfile import write_task
from FormalLLM.dsl import feedback
from FormalLLM.lean.agent import SOLVED
from FormalLLM.lean.lspec_agent import LSpecAgent
from FormalLLM.lean.task import LeanTask
from FormalLLM.llm.provider import LLMProvider

PICK_LOOP = {"law": "loop", "plan": "count i up to n, adding i + 1 to s"}
PICK_TERM = {"law": "term", "plan": "the next state"}
LOOP = {"law": "loop", "state": [["i", "nat", "0"], ["s", "nat", "0"]], "invariant": "s * 2 == i * (i + 1) and i <= n",
        "guard": "i < n", "variant": "n - i", "result": "s"}
BODY = {"law": "term", "expr": "(i + 1, s + (i + 1))"}
WRONG_BODY = {"law": "term", "expr": "(i + 1, s + i)"}


class Script(LLMProvider):
    def __init__(self, replies):
        self.replies, self.prompts = list(replies), []

    def generate(self, prompt, max_tokens=None):
        self.prompts.append(prompt)
        reply = self.replies.pop(0) if self.replies else WRONG_BODY
        return json.dumps(reply, ensure_ascii=False)


@pytest.fixture(scope="module")
def lean_full():
    """The engine's tactics need all of Mathlib (as in ``lspec_run.py``), not the smaller default imports."""
    from FormalLLM.lean.session import FULL_IMPORTS, LeanSession, LeanUnavailable
    try:
        session = LeanSession(imports=FULL_IMPORTS, startup_timeout=1200)
    except LeanUnavailable as error:
        pytest.skip(str(error))
    yield session
    session.close()


@pytest.fixture(scope="module")
def sum_task(tmp_path_factory):
    root = str(tmp_path_factory.mktemp("lspec_agent_tasks"))
    directory = write_task(root, "t_sum", "sumTo", [("n", "Nat")], "Nat", "Return 1 + 2 + ... + n.", "True",
                           "2 * result = n * (n + 1)", "(List.range (n + 1)).sum",
                           tests=[{"input": {"n": "4"}, "expected": 10, "unexpected": [11]}])
    return LeanTask.from_dir(directory)


def test_split_one_model_makes_both_calls(lean_full, sum_task):
    model = Script([PICK_LOOP, LOOP, PICK_TERM, BODY])
    result = LSpecAgent(model, "split", max_calls=10).solve(sum_task, lean_full)
    assert result.outcome == SOLVED and result.verified
    assert [c.outcome for c in result.calls] == ["selected", "applied", "selected", "applied"]
    assert "Choose the law for this goal" in model.prompts[0]
    assert "The law for this goal is `loop`. Plan: count i up to n" in model.prompts[1]


def test_split_two_models_each_get_only_their_own_calls(lean_full, sum_task):
    selector, applier = Script([PICK_LOOP, PICK_TERM]), Script([LOOP, BODY])
    result = LSpecAgent(applier, "split", max_calls=10, selector=selector).solve(sum_task, lean_full)
    assert result.verified
    assert len(selector.prompts) == 2 and all("Choose the law for this goal" in p for p in selector.prompts)
    assert len(applier.prompts) == 2 and all("The law for this goal is" in p for p in applier.prompts)


def test_split_refusals_go_where_feedback_recipient_says(lean_full, sum_task):
    """After a refused body, the next call is the selector's exactly when ``feedback.recipient`` names it."""
    selector_turn = {}

    class Routed(Script):                       # answers by role, so the script does not depend on the routing
        def generate(self, prompt, max_tokens=None):
            self.prompts.append(prompt)
            choose = "Choose the law for this goal" in prompt
            goal = "body" if "s_next" in prompt.split("\nGoal:\n")[-1] else "loop"   # the example mentions s_next too
            key = (choose, goal)
            selector_turn[key] = selector_turn.get(key, 0) + 1
            if choose:
                return json.dumps(PICK_LOOP if goal == "loop" else PICK_TERM)
            if goal == "loop":
                return json.dumps(LOOP)
            return json.dumps(WRONG_BODY if selector_turn[key] <= 2 else BODY)

    model = Routed([])
    result = LSpecAgent(model, "split", max_calls=10).solve(sum_task, lean_full)
    assert result.verified
    outcomes = [c.outcome for c in result.calls]
    refused_on_body = 0
    for k, outcome in enumerate(outcomes[:-1]):
        if outcome not in ("selected", "applied"):
            refused_on_body += 1
            to_selector = feedback.recipient(outcome, refused_on_body) == "selector"
            assert (outcomes[k + 1] == "selected") == to_selector, outcomes
    assert refused_on_body == 2

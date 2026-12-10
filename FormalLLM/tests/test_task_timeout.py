"""The per-task wall-clock limit (issue #1) stops the agent between steps, without Lean."""
from FormalLLM.lean.lspec_agent import LSpecAgent


class _Stub:
    complete = False
    step_budget = 1200.0

    def open_goals(self):
        raise AssertionError("no step should run once the time limit has passed")


class _Model:
    def generate(self, prompt, max_tokens=None):
        raise AssertionError("no model call once the time limit has passed")


def test_out_of_time_stops_before_any_step():
    result = LSpecAgent(_Model(), task_timeout=1e-9).solve(task=None, lean=None, derivation=_Stub())
    assert result.detail == "out of time" and not result.calls


def test_no_limit_by_default():
    assert LSpecAgent(_Model()).task_timeout is None

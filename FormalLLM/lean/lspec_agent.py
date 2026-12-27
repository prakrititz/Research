"""The whole loop in L_spec: the model refines a task from its specification to a proved program, one step at a time,
writing every step in L_spec; the translator turns it into Lean, the prover checks it, and a refusal comes back in
L_spec.

    agent = LSpecAgent(provider, workflow="joint")      # or "split": a selector call, then an applier call
    result = agent.solve(task, lean)                    # result.outcome: SOLVED | EXHAUSTED | NETWORK

The loop is the Lean agent's (``agent.py``), with the model's side in L_spec:

* the goal is shown in L_spec (``steps.goal_to_lspec``; a loop body's goal names the next state ``i_next, ...``);
* a reply is one step in L_spec (``steps.FIELDS``), never a proof: the prover proves every obligation (the paper's
  protocol);
* a step Lean rejects only for a conversion Python would not need is repaired (``repair.py``) and checked again;
* a refusal is described in L_spec (``feedback.py``): unreadable, false (with a counter-example) or unproved;
* ``split``: a selector names the law, an applier writes it; an unproved step or a goal failing twice goes back to
  the selector (``feedback.recipient``);
* a goal out of attempts withdraws the step that created it and the parent is tried again (``retractions``);
* ``samples``: an attempt draws up to that many replies and keeps the first the prover accepts (best of n);
* ``max_binds``: a goal already under that many ``bind`` steps may not take another; a bind names a value for later
  use, and a chain of them only postpones the goal (a rule on the shape of the derivation, the same for every task).

``judge`` is the check of one step, shared with the per-step harness (``benchmarks/lspec_applier.py``)."""
import json
import re
import os
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from FormalLLM.dsl import feedback, prompts, repair, steps
from FormalLLM.lean.agent import EXHAUSTED, NETWORK, SOLVED, AgentResult, Call
from FormalLLM.lean.engine import Derivation
from FormalLLM.lean.laws import IllFormed, law_from_json
from FormalLLM.llm.provider import LLMBudgetExhausted
from FormalLLM.llm.transport import ENDPOINT_CUTOFF_MARKS, TRANSPORT_FAILURE_MARK

LEVELS = ("translate", "elaborate", "prove")

#: the refusal of a bind past ``max_binds``: in ``split`` it goes back to the selector at once, since the applier is
#: held to the law `bind` and could only write another one
BIND_DEPTH = "bind_depth"


def bind_refusal(max_binds: int) -> str:
    return (f"Refused: this goal is already inside {max_binds} `bind` steps. A bind names a value to use later; another "
            f"one only postpones the goal. Write the value (`term`), split on a condition (`cases`) or write a `loop`.")


#: the refusal of a bind that only restates its own goal (GPT-5.4, he_071, 2026-12-21: three nested binds, each asking
#: for "a value with exactly the goal's property", before any value was written)
VACUOUS_BIND = ("Refused: this `bind` asks for a value with exactly the property this goal already asks for, so its first "
                "sub-goal is this same goal again and nothing is gained. Write the value (`term`), split on a condition "
                "(`cases`) or write a `loop`.")


def _same_lean(a: str, b: str) -> bool:
    from FormalLLM.dsl import lean_syntax
    try:
        return repr(lean_syntax.parse(a)) == repr(lean_syntax.parse(b))
    except Exception:
        return " ".join(a.split()) == " ".join(b.split())


def vacuous_bind(goal, engine: dict) -> bool:
    """``engine`` (a bind with ``prop``) asks for a ``var : type`` with the property of ``goal`` itself, when the
    goal is ``(fun (v : type) => P) ⟪r⟫``: the bind's first sub-goal would be ``goal`` again, up to the variable's
    name."""
    import re
    from FormalLLM.lean.laws import HOLE
    if engine.get("law") != "bind" or not engine.get("prop") or not engine.get("var"):
        return False
    m = re.fullmatch(r"\(fun \((\w+) : (.+?)\) => (.*)\) " + re.escape(HOLE), goal.post.strip(), re.S)
    if not m:
        return False
    v, typ, body = m.groups()
    if " ".join(typ.split()) != " ".join(str(engine.get("type", "")).split()):
        return False
    prop = re.sub(rf"(?<![\w.']){re.escape(engine['var'])}(?![\w'])", v, engine["prop"])
    return _same_lean(body, prop)


# --- one step --------------------------------------------------------------------------------------------------------

#: wall-clock seconds the prover may spend on one model step's obligations before reporting the rest unproved
#: (``Derivation.step_budget``; FORMALLLM_STEP_BUDGET overrides, 0 for none)
STEP_BUDGET = float(os.environ.get("FORMALLLM_STEP_BUDGET", "1200")) or None


def scope_of(goal) -> list:
    return [n for n, _ in goal.ctx] + [n for n, _ in goal.hyps]


def elaboration_error(d: Derivation, goal, engine: dict):
    """The first obligation of ``engine`` (an engine step) at ``goal`` that does not type-check, with Lean's error;
    None when all do."""
    with d.phase("step_elaborate"):
        return _elaboration_error(d, goal, engine)


def _elaboration_error(d: Derivation, goal, engine: dict):
    expansion = law_from_json(engine).expand(goal, lambda: 10 ** 6)
    for k, ob in enumerate(expansion.obligations):
        if ob.body is not None:
            verdict = d._check(ob, f"wf{goal.id}_{k}")
            error = None if verdict.proved else (verdict.message or verdict.status)
        else:
            reply = d._run(f"example {ob.binders} :\n    {ob.statement} := by\n  sorry\n")
            error = "timeout" if reply.timed_out else (reply.errors[0] if reply.errors else None)
        if error:
            return ob, error
    return None


def _bare_helpers(d: Derivation, engine: dict, scope) -> tuple:
    """Every bare ``let rec`` helper of the postcondition in ``engine`` read as that helper, before Lean sees it: an unknown
    lower-case name in an obligation is otherwise an auto-bound variable, so the step type-checks and cannot be proved
    (gpt-oss-120b, Verina advanced_24, 2026-11-16: a bind's value ``subsequences(nums)...``). (engine, note)."""
    import json as _json
    import re as _re
    post = d.task.post_name
    body = d.task.prelude.split(f"def {post}", 1)
    helpers = _re.findall(r"let rec (\w+)", body[1].split("\ndef ", 1)[0]) if len(body) > 1 else []
    text = _json.dumps(engine)
    names = [h for h in helpers if h not in scope and _re.search(rf"(?<![\w.']){_re.escape(h)}(?![\w'])", text)
             # a name the step binds itself (its own `let rec subsequences`, a `fun` parameter) is that binding
             and not _re.search(rf"\blet\s+(?:rec\s+)?{_re.escape(h)}\b|\bfun\b[^=]*?(?<![\w.']){_re.escape(h)}\b[^=]*?=>",
                                text)]
    if not names:
        return engine, ""
    candidate = _local_helpers(d, engine, "unknown identifier", names)
    return (candidate[0][0], candidate[0][1]) if candidate else (engine, "")


def _local_helpers(d: Derivation, engine: dict, error: str, given=None):
    """An unknown name that is a ``let rec`` helper of the postcondition (``subsequences`` inside ``lengthOfLIS_postcond``)
    read as that helper (``lengthOfLIS_postcond.subsequences``): gpt-oss-120b, Verina advanced_24, 2026-11-15."""
    import json as _json
    import re as _re
    post = d.task.post_name
    body = d.task.prelude.split(f"def {post}", 1)
    helpers = _re.findall(r"let rec (\w+)", body[1].split("\ndef ", 1)[0]) if len(body) > 1 else []
    m = (_re.search(r"[Uu]nknown (?:identifier|constant) [`'«]?([A-Za-z_][\w']*)", error)
         or _re.search(r"Function expected at\s+([A-Za-z_][\w']*)", error))
    if given:
        names = list(given)
    elif m and m.group(1) in helpers:
        names = [m.group(1)]
    elif "Function expected" in error or "nknown identifier" in error:
        text = _json.dumps(engine)              # the error does not name it: every helper used by its bare name
        names = [h for h in helpers if _re.search(rf"(?<![\w.']){_re.escape(h)}(?![\w'])", text)]
    else:
        names = []
    if not names:
        return []

    def fix(value):
        if isinstance(value, str):
            for name in names:
                value = _re.sub(rf"(?<![\w.']){_re.escape(name)}(?![\w'])", f"{post}.{name}", value)
            return value
        if isinstance(value, list):
            return [fix(v) for v in value]
        if isinstance(value, dict):
            return {k: fix(v) for k, v in value.items()}
        return value
    candidate = fix(_json.loads(_json.dumps(engine)))
    shown = ", ".join(f"`{n}` as `{post}.{n}`" for n in names)
    return [(candidate, f"the postcondition's helpers read by name: {shown}")] if candidate != engine else []


def _ascribed(goal, engine: dict, error: str) -> list:
    """A ``term`` Lean could not type for want of an expected type (``[]`` in a loop's next state, GPT-5.4, he_001,
    2026-12-21: each projection of the tuple is elaborated on its own, so ``[]`` has no element type): the term with
    the goal's own result type as its expected type, ``((expr) : T)``."""
    if engine.get("law") != "term" or not isinstance(engine.get("expr"), str) or not goal.ret:
        return []
    if not re.search(r"don't know how to synthesize|typeclass instance problem is stuck|failed to infer", error):
        return []
    return [({**engine, "expr": f"(({engine['expr']}) : {goal.ret})"}, "the value read with the goal's type")]


def repaired(d: Derivation, goal, engine: dict, failure, rounds: int = 3):
    """``engine`` with the conversions Lean's errors call for (``repair.py``), when they make it type-check: (the
    repaired step, the reasons); None otherwise. A candidate that changes the error is kept for the next round."""
    current, notes = engine, []
    for _ in range(rounds):
        progress = None
        for candidate, why in (_local_helpers(d, current, failure[1]) + repair.repairs(current, failure[1])
                               + _ascribed(goal, current, failure[1])):
            try:
                after = elaboration_error(d, goal, candidate)
            except (IllFormed, KeyError, TypeError, ValueError):
                continue
            if after is None:
                return candidate, notes + [why]
            if progress is None and after[1] != failure[1]:
                progress = (candidate, why, after)
        if progress is None:
            return None
        current, failure = progress[0], progress[2]
        notes.append(progress[1])
    return None


@dataclass
class Judgement:
    kind: str                                   # feedback.ACCEPTED | UNREADABLE | FALSE | UNPROVED
    message: str = ""                           # the refusal, in L_spec
    note: str = ""                              # what the translator converted (``repair.py``), if anything
    engine: Optional[dict] = None               # the step as applied (Lean text)


def _read(written: dict, goal, scope):
    """The step in Lean and its law, expanded at ``goal`` (raises when it cannot be read)."""
    engine = steps.to_engine(written, scope, steps.string_vars(goal.ctx))
    law = law_from_json(engine)
    law.expand(goal, lambda: 10 ** 6)
    return engine, law


def judge(d: Derivation, goal, written: dict, level: str = "prove", loop_body: bool = False,
          use_repair: bool = True, lemmas: bool = False) -> Judgement:
    """Translate the model's step ``written`` and check it at ``goal`` to ``level``; at ``prove`` an accepted step
    stays applied in ``d``. Helper lemmas in the step are dropped (the model never writes proofs) unless ``lemmas``
    (checking the hand-written derivations, which bring some)."""
    scope = scope_of(goal)
    note = ""
    try:
        engine, law = _read(written, goal, scope)
    except (steps.StepError, IllFormed, KeyError, TypeError, ValueError) as error:
        typo = repair.text_repairs(written) if use_repair else None
        try:
            if typo is None:
                raise error
            engine, law = _read(typo[0], goal, scope)
            note = typo[1]
        except (steps.StepError, IllFormed, KeyError, TypeError, ValueError):
            return Judgement(feedback.UNREADABLE, feedback.unreadable(error))
    if vacuous_bind(goal, engine):
        return Judgement(feedback.UNPROVED, VACUOUS_BIND, note, engine)
    engine, helpers_note = _bare_helpers(d, engine, scope)
    if helpers_note:
        law = law_from_json(engine)
        note = "; ".join(([note] if note else []) + [helpers_note])
    if level == "translate":
        return Judgement(feedback.ACCEPTED, note=note, engine=engine)
    failure = elaboration_error(d, goal, engine)
    if failure and use_repair:
        fixed = repaired(d, goal, engine, failure)
        if fixed:
            before, (engine, why) = engine, fixed
            law = law_from_json(engine)
            note = ("; ".join(([note] if note else []) + list(why)) + "\n"
                    + repair.describe(before, engine, lambda t: feedback._lspec(t, scope)))
            failure = None
    if failure:
        ob, error = failure
        shown = feedback.lean_error(error)
        return Judgement(feedback.UNREADABLE,
                         f"Lean cannot read the step: {ob.description}: this does not type-check.\n"
                         f"  {feedback._lspec(feedback.closed_statement(ob), scope)}\n"
                         f"  Lean's error: {shown}" + feedback.hints(shown, feedback.TYPE_HINTS))
    if level == "elaborate":
        return Judgement(feedback.ACCEPTED, note=note, engine=engine)
    result = d.apply(goal.id, law, (engine.get("lemmas") or ()) if lemmas else ())
    kind = feedback.kind_of(result)
    message = "" if result.ok else feedback.describe(result, loop_body, scope)
    if note and kind != feedback.ACCEPTED:
        message = f"(The translator read your step with conversions: {note.strip()})\n" + message
    return Judgement(kind, message, note, engine)


# --- positions in the derivation -------------------------------------------------------------------------------------

def parents(d: Derivation) -> Dict[int, object]:
    """goal id -> the node whose law created it."""
    out, stack = {}, [d.root]
    while stack:
        node = stack.pop()
        for child in node.children:
            out[child.goal.id] = node
            stack.append(child)
    return out


def path_of(d: Derivation, goal_id: int) -> str:
    """``0.1.0``: the goal's position, as ``benchmarks/lspec_steps.walk`` numbers the steps of a tree."""
    up = parents(d)
    parts, gid = [], goal_id
    while gid in up:
        parent = up[gid]
        parts.append(str([c.goal.id for c in parent.children].index(gid)))
        gid = parent.goal.id
    return ".".join(["0"] + parts[::-1])


def loop_state(d: Derivation, goal_id: int) -> Optional[List[str]]:
    """The state names when the goal is a loop's body (its first child), else None."""
    parent = parents(d).get(goal_id)
    if parent is not None and getattr(parent.law, "kind", "") == "loop" and parent.children[0].goal.id == goal_id:
        return [n for n, _ in parent.law.state]
    return None


def goal_key(d: Derivation, goal) -> str:
    """A goal's identity across withdrawals: its text as the model reads it, hypothesis names aside."""
    import re
    text = steps.goal_text(steps.goal_to_lspec(goal, loop_state(d, goal.id)))
    return re.sub(r"\bh\d+\w*", "h", text)


def _norm(text: str) -> str:
    return "".join(text.split())


def _same_step(step: str, earlier: List[str]) -> bool:
    return _norm(step) in {_norm(e) for e in earlier}


def known_condition(goal, cond: str) -> Optional[str]:
    """The assumption that already decides ``cond`` (it or its negation), else None."""
    try:
        lean = steps.to_lean(cond, "cond", scope_of(goal), steps.string_vars(goal.ctx))
    except Exception:
        return None
    # exactly the hypotheses a `cases` on it adds (``laws.Cases``): `(c)` and `¬ (c)`
    forms = {_norm(f"({lean})"), _norm(f"¬ ({lean})")}
    for name, prop in goal.hyps:
        if _norm(prop) in forms:
            return name
    return None


def binds_above(d: Derivation, goal_id: int) -> int:
    up, count, gid = parents(d), 0, goal_id
    while gid in up:
        node = up[gid]
        count += getattr(node.law, "kind", "") == "bind"
        gid = node.goal.id
    return count


#: a `cases` is refused when the path above it already holds this many `cases` on the same condition with other
#: constants: an enumeration of values one constant at a time (GPT-5.4, he_071, 2026-12-21: `area <= (k / 100 + 1 / 200) ** 2`
#: for k = 1, 2, ..., 12, until its 30 calls ran out; the area is unbounded, so it could never finish). A rule on the
#: shape of the derivation, the same for every task, like ``max_binds``
LADDER = 6


def _shape(cond: str) -> str:
    return re.sub(r"(?<![\w.'])\d+(?:\.\d+)?", "#", " ".join(cond.split()))


def ladder_above(d: Derivation, goal_id: int, cond: str) -> int:
    """How many `cases` above ``goal_id`` split on ``cond`` (Lean) with other numeric constants."""
    key, up, gid, count = _shape(cond), parents(d), goal_id, 0
    while gid in up:
        node = up[gid]
        if getattr(node.law, "kind", "") == "cases" and _shape(node.law.cond) == key and \
                " ".join(node.law.cond.split()) != " ".join(cond.split()):
            count += 1
        gid = node.goal.id
    return count


#: a square root from another library (GPT-5.4, he_071, 2026-12-22: Mathlib's `Rat.sqrt` takes the roots of the
#: numerator and the denominator separately, so `Rat.sqrt(3 / 16) == 1 / 4`, not 0.433; it type-checks, and the step
#: could only come back unproved). A fact about the library, the same for every task
FOREIGN_SQRT = re.compile(r"\b(?:Rat|Real|NNReal|Float|math)\.sqrt\b")
SQRT_REFUSAL = ("Refused: `Rat.sqrt` (and `Real.sqrt`, `Float.sqrt`, `math.sqrt`) is not the square root of a `rat`: "
                "`Rat.sqrt(3 / 16) == 1 / 4`. Write " + feedback.SQRT_SPELLING + ".")

#: a program that lists every subsequence (2^n steps): Verina's own enumeration (`acc ++ acc.map (fun sub => x :: sub)`),
#: `sublists`, a task's local `subsequences`, or a loop over the 2^n subsets as numbers. Lean proves such a program
#: correct at once (it is the specification), but it cannot run on large inputs: 11 of the 173 verified Verina programs
#: were this (2026-12-23). Read in the step's code (not its invariant or a bind's property); refused with the library's
#: efficient algorithms, unless the run allows exponential programs (``--allow-exponential``)
EXPONENTIAL = re.compile(r"\+\+ \(?(?:List\.map \(fun (\w+) => \w+ :: \1\)|\(?\w+\.map \(fun (\w+) => \w+ :: \2\))"
                         r"|\bsublists\b|\bsubsequences\b|\bpowerset\b|List\.range \(2 \^")
EXPONENTIAL_REFUSAL = ("Refused: this program lists every subsequence, which takes 2^n steps: it cannot run on large "
                       "inputs. " + prompts.EFFICIENT_FACT)
#: the fields of a step that are code (run by the program), as opposed to statements about it
_NOT_CODE = {"invariant", "variant", "prop", "lemmas", "law", "type"}


def exponential_code(written: dict, goal) -> bool:
    """Does the step's code enumerate every subsequence? Read in its Lean form (L_spec spells it many ways)."""
    try:
        lean = steps.to_engine(written, scope_of(goal), steps.string_vars(goal.ctx))
    except Exception:
        lean = written
    code = " ".join(json.dumps(v, ensure_ascii=False) if not isinstance(v, str) else v
                    for k, v in lean.items() if k not in _NOT_CODE)
    return bool(EXPONENTIAL.search(code))


#: a search up to an input number, on a specification that states its value by such a search (``prompts.SEARCH_FACTS``):
#: `any`/`all`/`find?` over `List.range (n + c)`, a decided bounded quantifier `∀ d, d < n → ...` (written out or through
#: a definition of the specification), or a loop counting up to the input whose result is a yes/no or a number. It
#: takes as many steps as the input's value (2026-12-25: GPT-5.4 mini wrote 9 such programs of 14 verified, with the
#: hint shown). Loops that build an output (a list of every prime below n) are not refused: their cost is the output's
def _bound(x: str) -> str:
    return rf"\(?{re.escape(x)}(?:\.toNat|\.natAbs)?\)?(?: \+ \d+)?\)?"


def value_search(written: dict, goal, task) -> Optional[str]:
    prelude = getattr(task, "prelude", "") or ""
    facts = [fact for pattern, fact in prompts.SEARCH_FACTS if pattern.search(prelude)]
    if not facts:
        return None
    numbers = [name for name, typ in getattr(task, "params", []) if typ.strip() in ("Nat", "ℕ", "Int", "ℤ")]
    if not numbers:
        return None
    # a variable bound to an input number (``m = a.natAbs``: GPT-5.4 mini, he_077, 2026-12-25) searches it as well
    for _, hyp in getattr(goal, "hyps", None) or []:
        for x in list(numbers):
            m = re.fullmatch(rf"\(?(\w+) = \(?{re.escape(x)}(?:\.natAbs|\.toNat)?\)?\)?", str(hyp).strip())
            if m and m.group(1) not in numbers:
                numbers.append(m.group(1))
    try:
        lean = steps.to_engine(written, scope_of(goal), steps.string_vars(goal.ctx))
    except Exception:
        lean = written
    code = " ".join(json.dumps(v, ensure_ascii=False) if not isinstance(v, str) else v
                    for k, v in lean.items() if k not in _NOT_CODE)
    # definitions of the specification that are themselves such a search (``primeSpec n``: ∀ d, d < n → ...)
    searching = [m.group(1) for m in re.finditer(r"def (\w+) \(([\w']+) : (?:Nat|Int|ℕ|ℤ)\)[^:]*: Prop :=([^\n]*)", prelude)
                 if re.search(rf"[∀∃] \w+,? \(?\w+ < {re.escape(m.group(2))}\b", m.group(3))]
    for x in numbers:
        bound = _bound(x)
        hit = (re.search(rf"\(List\.range \(?{bound}\)\.(?:any|all|find\?)", code)
               or re.search(rf"[∀∃] \w+,? \(?\(?\w+ < {bound}", code)
               or any(re.search(rf"\b{re.escape(f)} \(?{re.escape(x)}\b", code) for f in searching))
        if not hit and lean.get("law") == "loop":
            variant = str(lean.get("variant", ""))
            types = {str(v[0]): str(v[1]) for v in lean.get("state", []) if isinstance(v, (list, tuple)) and len(v) >= 2}
            result = str(lean.get("result", ""))
            if re.fullmatch(rf"\(?{bound} - \w+\)?", variant.strip()) and types.get(result.strip()) in ("Bool", "Nat", "Int", "ℕ", "ℤ"):
                hit = True
        if hit:
            return (f"Refused: this program searches every number up to the input `{x}`, which takes as many steps as "
                    f"`{x}` (it may be 10^9). " + " ".join(facts))
    return None


def ladder_refusal(count: int) -> str:
    return (f"Refused: {count} `cases` above this goal already split on the same condition with other constants. This "
            "enumerates values one constant at a time, and it cannot finish when the input's range is unbounded. Write "
            "the value as a formula (`term`) or compute it with a `loop`.")


# --- the loop --------------------------------------------------------------------------------------------------------

@dataclass
class LSpecCall(Call):
    law: Optional[str] = None
    note: str = ""


class LSpecAgent:
    def __init__(self, provider, workflow: str = "joint", max_calls: int = 30, attempts_per_goal: int = 4,
                 retractions: int = 3, max_binds: int = 3, use_repair: bool = True, max_tokens: int = 4096,
                 examples: int = 0, pool: str = "cross", samples: int = 1, lemmas: bool = False,
                 fitted: bool = False, selector=None, task_timeout: Optional[float] = None,
                 refuse_exponential: bool = True):
        if workflow not in ("joint", "split"):
            raise ValueError("workflow: joint or split")
        # split: the model that chooses the law; by default the same model as the one writing it (the paper's two
        # calls to one LLM). A different one gives the two-model variant; a shared OpenAI cap covers both.
        self.selector = selector if selector is not None else provider
        self.lemmas = lemmas    # helper lemmas in a reply are proved and used: only for checking the gold derivations
        self.fitted = fitted    # the task-specific lemmas of ``fitted.py`` are in the helper set from the start
        self.refuse_exponential = refuse_exponential   # a program listing every subsequence is refused (EXPONENTIAL)
        self.provider, self.workflow, self.max_calls = provider, workflow, max_calls
        self.attempts_per_goal, self.retractions, self.max_binds = attempts_per_goal, retractions, max_binds
        self.use_repair, self.max_tokens = use_repair, max_tokens
        self.examples, self.pool = examples, pool             # worked examples in the prompt (``examples.py``)
        self.samples = max(1, samples)                        # replies drawn per attempt (best of n)
        # wall-clock seconds for the whole task (None: no limit). Across 1,241 solved runs none took over 56 min, while a
        # failing task could spend 5 h refusing steps (Verina advanced_42, GPT-5.4, 2026-12-09; issue #1)
        self.task_timeout = task_timeout

    def _ask(self, prompt: str, selector: bool = False) -> str:
        return (self.selector if selector else self.provider).generate(prompt, max_tokens=self.max_tokens)

    def solve(self, task, lean, derivation: Optional[Derivation] = None) -> AgentResult:
        d = derivation or Derivation(task, lean)
        if self.fitted:
            from FormalLLM.lean import fitted
            fitted.admit(d, task.id)
        if not hasattr(self.provider, "at_goal") and d.step_budget is None:
            d.step_budget = STEP_BUDGET                    # a model's step: bounded prover time (a scripted/gold one: none)
        result = AgentResult(EXHAUSTED, d)
        failures: Dict[int, List[str]] = {}
        attempts: Dict[int, int] = {}
        to_selector: Dict[int, bool] = {}
        chosen: Dict[int, Tuple[str, Optional[str]]] = {}
        # A goal withdrawn with its parent's step comes back with a new id when the same step is chosen again: what was
        # refused there, and how often, is kept by the goal's text (gpt-oss-120b, Verina basic_49, 2026-11-19: the same
        # `cases` re-chosen 4 times, each time the same refused value 4 times on an identical goal with no history)
        by_text: Dict[str, Tuple[int, List[str]]] = {}
        self._withdrawn: Dict[str, List[str]] = {}         # goal text -> the steps withdrawn there
        self._applied: Dict[int, str] = {}                 # goal id -> the step (L_spec) applied there
        deadline = time.time() + self.task_timeout if self.task_timeout else None
        per_step = d.step_budget
        while not d.complete:
            if len(result.calls) >= self.max_calls:
                result.detail = "out of model calls"
                break
            if deadline is not None:
                left = deadline - time.time()
                if left <= 0:
                    result.detail = "out of time"
                    break
                d.step_budget = min(per_step, left) if per_step else left   # a step cannot run far past the limit
            goal = d.open_goals()[0]
            key = goal_key(d, goal)
            if goal.id not in attempts and goal.id not in failures and key in by_text:
                attempts[goal.id], past = by_text[key]
                failures[goal.id] = list(past)
            if attempts.get(goal.id, 0) >= self.attempts_per_goal:
                parent = parents(d).get(goal.id)
                if parent is None or result.retractions >= self.retractions:
                    result.detail = f"goal {goal.id} failed {attempts[goal.id]} times"
                    break
                failures.setdefault(parent.goal.id, []).append(
                    f"The step you chose here was withdrawn: its sub-goal could not be solved after "
                    f"{attempts[goal.id]} attempts. Choose a different step.")
                if parent.goal.id in self._applied:
                    self._withdrawn.setdefault(goal_key(d, parent.goal), []).append(self._applied[parent.goal.id])
                d.retract(parent.goal.id)
                attempts[parent.goal.id] = attempts.get(parent.goal.id, 0) + 1
                to_selector[parent.goal.id] = True
                for gid in list(attempts):                  # the withdrawn sub-goals no longer exist
                    if gid not in d.nodes:
                        attempts.pop(gid)
                result.retractions += 1
                continue
            for model in {id(m): m for m in (self.provider, self.selector)}.values():
                if hasattr(model, "at_goal"):                # a scripted model (tests, gold) follows the position
                    model.at_goal(path_of(d, goal.id), scope_of(goal))
            state = loop_state(d, goal.id)
            shown = steps.goal_text(steps.goal_to_lspec(goal, state))
            self._withdrawn_here = self._withdrawn.get(key, [])
            try:
                calls = self._one_call(d, task, goal, shown, state, failures, chosen, to_selector)
            except LLMBudgetExhausted:                     # the whole run's money is spent: stop, never call again
                raise
            except Exception as error:                     # the provider raises once its own retries are used up
                message = str(error)
                result.calls.append(LSpecCall(goal.id, "", "", "network", message[:200]))
                if any(mark in message for mark in ENDPOINT_CUTOFF_MARKS) or TRANSPORT_FAILURE_MARK in message:
                    result.outcome, result.detail = NETWORK, message[:200]
                    return result
                continue
            result.calls.extend(calls)
            if calls[-1].outcome not in ("applied", "selected"):
                attempts[goal.id] = attempts.get(goal.id, 0) + 1
                by_text[key] = (attempts[goal.id], list(failures.get(goal.id, [])))
        if d.complete:
            result.certificate = d.certify()
            result.outcome = SOLVED if result.certificate.verified else EXHAUSTED
            if not result.certificate.verified:
                result.detail = "the finished term was not accepted: " + "; ".join(result.certificate.errors)[:200]
        return result

    def _one_call(self, d, task, goal, shown, state, failures, chosen, to_selector) -> List[LSpecCall]:
        """One attempt at ``goal``: in ``split``, the selector when the goal has no law yet (or a refusal went back
        to it), otherwise the applier (``samples`` replies, the first accepted one kept)."""
        from FormalLLM.dsl import examples
        past = failures.get(goal.id, [])

        def shown_examples(law=None):
            return examples.for_prompt(task, shown, law, self.examples, self.pool)
        if self.workflow == "split" and (goal.id not in chosen or to_selector.get(goal.id)):
            prompt = prompts.selector_prompt(task, shown, past, shown_examples())
            reply = self._ask(prompt, selector=True)
            to_selector[goal.id] = False
            try:
                picked = prompts.parse_reply(reply)
                law, plan = str(picked.get("law")), picked.get("plan")
                steps.fields_for(law)
            except steps.StepError as error:
                text = feedback.unreadable(error)
                failures.setdefault(goal.id, []).append(f"Attempt: {reply[:300]}\n{text}")
                to_selector[goal.id] = True
                return [LSpecCall(goal.id, prompt, reply, "unreadable", text)]
            if law == "bind" and binds_above(d, goal.id) >= self.max_binds:   # refused here: no applier call spent
                text = bind_refusal(self.max_binds)
                failures.setdefault(goal.id, []).append(f"Attempt: law bind\n{text}")
                to_selector[goal.id] = True
                return [LSpecCall(goal.id, prompt, reply, "refused", text, law="bind")]
            chosen[goal.id] = (law, plan)
            return [LSpecCall(goal.id, prompt, reply, "selected", law=law)]
        if self.workflow == "split":
            law, plan = chosen[goal.id]
            prompt = prompts.applier_prompt(task, shown, law, plan, past, shown_examples(law))
        else:
            law, prompt = None, prompts.joint_prompt(task, shown, past, shown_examples())
        calls, refused = [], []
        for _ in range(self.samples):                      # best of n: the first reply the prover accepts is kept
            call, text, kind = self._write(d, goal, prompt, law, state)
            calls.append(call)
            if call.outcome == "applied":
                return calls
            if text not in [t for t, _ in refused]:
                refused.append((text, kind))
        for text, kind in refused[:2]:                     # what the model reads next time: at most two refusals
            failures.setdefault(goal.id, []).append(text)
            if self.workflow == "split" and (kind == BIND_DEPTH
                                             or feedback.recipient(kind, len(failures[goal.id])) == "selector"):
                to_selector[goal.id] = True
        return calls

    def _write(self, d, goal, prompt: str, law: Optional[str], state):
        """One reply at ``goal``, judged: (the call, the refusal as the model will read it, its kind)."""
        reply = self._ask(prompt)
        try:
            written = prompts.parse_reply(reply)
            if isinstance(written, dict):
                written.pop("plan", None)                  # the model's optional plan (``prompts.LAWS``): not part of
            if law is not None:                            # the step, kept only in the saved reply
                written["law"] = law
        except steps.StepError as error:
            text = feedback.unreadable(error)
            return LSpecCall(goal.id, prompt, reply, "unreadable", text), f"Attempt: {reply[:300]}\n{text}", \
                feedback.UNREADABLE
        if written.get("law") == "bind" and binds_above(d, goal.id) >= self.max_binds:
            text = bind_refusal(self.max_binds)
            return (LSpecCall(goal.id, prompt, reply, "refused", text, law="bind"),
                    f"Attempt: {prompts.show_step(written)}\n{text}", BIND_DEPTH)
        shown_step = prompts.show_step(written)
        refusal = None
        if _same_step(shown_step, getattr(self, "_withdrawn_here", [])):
            refusal = ("Refused: this exact step was chosen here before and withdrawn (its sub-goal could not be "
                       "solved). Choose a different step.")
        elif FOREIGN_SQRT.search(shown_step):
            refusal = SQRT_REFUSAL
        elif self.refuse_exponential and exponential_code(written, goal):
            refusal = EXPONENTIAL_REFUSAL
        elif self.refuse_exponential and value_search(written, goal, d.task):
            refusal = value_search(written, goal, d.task)
        elif written.get("law") == "cases" and isinstance(written.get("cond"), str):
            known = known_condition(goal, written["cond"])
            try:
                lean_cond = steps.to_engine(written, scope_of(goal), steps.string_vars(goal.ctx)).get("cond", "")
            except Exception:
                lean_cond = ""
            rungs = ladder_above(d, goal.id, lean_cond) if lean_cond else 0
            if rungs >= LADDER:
                refusal = ladder_refusal(rungs)
            elif known:
                refusal = (f"Refused: `{written['cond']}` is already decided at this goal (assumption {known}): "
                           "splitting on it again changes nothing. Use the assumption and write this case's step.")
        if refusal:
            return (LSpecCall(goal.id, prompt, reply, "refused", refusal, law=written.get("law")),
                    f"Attempt: {shown_step}\n{refusal}", feedback.UNPROVED)
        verdict = judge(d, goal, written, "prove", loop_body=state is not None, use_repair=self.use_repair,
                        lemmas=self.lemmas)
        call = LSpecCall(goal.id, prompt, reply, "applied" if verdict.kind == feedback.ACCEPTED else verdict.kind,
                         verdict.message[:3000], law=written.get("law"), note=verdict.note)
        if verdict.kind == feedback.ACCEPTED and hasattr(self, "_applied"):
            self._applied[goal.id] = shown_step
        return call, f"Attempt: {shown_step}\n{verdict.message}", verdict.kind


class GoldModel:
    """Answers at every goal with the hand-written derivation's step there (in L_spec), so the whole loop is tested
    without a model: every task whose derivation the prover accepts must come out SOLVED."""
    name = "gold"

    def __init__(self, tree: dict):
        self.tree, self.path, self.scope = tree, "0", []

    def at_goal(self, path: str, scope):
        self.path, self.scope = path, scope

    def _step(self) -> dict:
        node = self.tree
        for k in self.path.split(".")[1:]:
            node = (node.get("children") or [])[int(k)]
        return {k: v for k, v in node.items() if k != "children"}

    def generate(self, prompt: str, max_tokens=None) -> str:
        step = self._step()
        if "Choose the law for this goal" in prompt:
            return json.dumps({"law": step["law"], "plan": ""})
        return json.dumps(steps.from_engine(step, self.scope), ensure_ascii=False)

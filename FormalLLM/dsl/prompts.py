"""What the model reads when it writes L_spec: the task's specification, the goal, and the laws, for both workflows.

* ``joint``: one model chooses the law and writes it (``joint_prompt``; the reply is a whole step, ``steps.FIELDS``).
* ``split``: a selector names the law and says in a sentence how it will be used (``selector_prompt``), then an applier
  writes that law's fields (``applier_prompt``).

The protocol is the paper's: the model never writes proofs or lemmas; the prover proves every obligation, and a step it
cannot prove is refused with the reason (``feedback.py``). Nothing here depends on the task beyond its own text."""
import json
import re
from typing import List, Optional

from FormalLLM.dsl import cheatsheet, defs, steps

LAWS = """A goal asks for a value with a given type and property, in a context of inputs and assumptions. A step is one
refinement law, written as a JSON object whose expressions are L_spec:

1. term: the value is an expression. The prover must show the property for it from the assumptions.
   {"law": "term", "expr": "<expression>"}
2. cases: split on a condition; one new goal assumes it, the other assumes its negation. Use it when the answer
   differs by case.
   {"law": "cases", "cond": "<condition>"}
3. bind: first find a value `var` of type `type` with property `prop`, then continue with it (and `prop`) available.
   Use it to compute something once and reuse it. `prop` is a statement about `var` (true or false), not a value;
   to name a known value write "value" instead of "prop" (it means `var == value`).
   {"law": "bind", "var": "<new name>", "type": "<type>", "prop": "<property of var>"}
   {"law": "bind", "var": "m", "type": "rat", "value": "sum(l) / (len(l) as rat)"}
4. loop: state variables with their types and initial values; repeat while `guard`. `invariant` must hold at the start,
   be kept by every iteration, and, together with `not guard`, imply the goal's property for `result`. `variant` is a
   nat that every iteration makes smaller. The new goal is the loop body: find the next state (usually a `term` that is
   a tuple).
   {"law": "loop", "state": [["i", "nat", "0"], ["acc", "int", "0"]], "invariant": "<property of the state>",
    "guard": "<condition>", "variant": "<nat expression>", "result": "<expression over the state>"}

Every expression is a JSON string, including numbers and booleans ("0", "False", "[]"). New names (bind variable,
state variables) must not already be in scope. You never write proofs: if the prover cannot
prove a step it is refused with the reason, and you write a different one.

Choosing a step: the most direct correct step is the easiest to prove. When the value can be written as one
expression with library functions (`sum`, `max`, `sorted`, `map`, `filter`, comprehensions, `any`, `all`, string
methods), a `term` that writes it, close to the specification's own wording, is usually proved at once; the functions
the specification itself defines may be called in a step too. A `loop` is
for values no library expression computes: its invariant must hold at the start, be kept by every iteration and imply
the goal, so keep it close to the specification. You may start the JSON object with a short "plan" (one or two
sentences: which value, condition or loop, and why it meets the specification); it is not checked."""

EXAMPLE = """Example. Goal: inputs n: nat; find result: nat such that 2 * result == n * (n + 1).
{"law": "loop", "state": [["i", "nat", "0"], ["s", "nat", "0"]], "invariant": "s * 2 == i * (i + 1) and i <= n",
 "guard": "i < n", "variant": "n - i", "result": "s"}
The loop body's goal: find (i_next, s_next) such that s_next * 2 == i_next * (i_next + 1) and i_next <= n and
n - i_next < n - i. Answer:
{"law": "term", "expr": "(i + 1, s + (i + 1))"}"""


def specification(prelude: str) -> str:
    """The task's definitions in L_spec (a command L_spec does not cover is shown as Lean, marked)."""
    return "\n\n".join(defs.show_lspec(item) for item in defs.read(prelude)
                       if not (isinstance(item, defs.Verbatim)
                               and item.source.split()[0] in ("open", "set_option", "namespace", "end", "section")))


#: a specification that ranges over every subsequence: Verina's `acc ++ acc.map (fun sub => x :: sub)`, a local
#: `rest ++ rest.map (fun r => x :: r)`, or `sublists`. Computed as written it takes 2^n steps (11 Verina tasks, 2026-12-24)
ENUMERATES = re.compile(r"\+\+ \(?(?:List\.map \(fun (\w+) => \w+ :: \1\)|\(?\w+\.map \(fun (\w+) => \w+ :: \2\))"
                        r"|\bsublists\b")
#: shown with such a specification, and in the refusal of a program that enumerates (``lspec_agent.EXPONENTIAL``)
EFFICIENT_FACT = ("Computed as written, a property over every subsequence takes 2^n steps, and a program that lists every "
                  "subsequence is refused. The library has the efficient algorithms, each proved correct: "
                  "`lis_length(l)`, the length of the longest strictly increasing subsequence of a `list[int]` (n² steps); "
                  "`lcs(a, b)`, a longest common subsequence of two lists, itself a list (`len(lcs(a, b))` is its length; "
                  "n·m steps); `max_product(l)`, the largest product of a nonempty subsequence of a nonempty `list[int]` "
                  "(n steps).")


#: specifications that state a value by a search over every number up to the input (or below 10^n, or over every walk):
#: computed as written, the program takes as many steps as that value (2026-12-25: 20 HumanEval and Verina programs,
#: our own derivations included, were proved correct and ran for hours on large inputs). Each with the library's
#: efficient functions (proved correct in ``lemmas.py``; the prover closes these goals with them)
SEARCH_FACTS = [
    (re.compile(r"% \w+ ≠ 0|Nat\.Prime|∣ \w+"),
     "Primes and divisors: `is_prime(n)` and `Nat.minFac(n)` (the least prime factor of `n`) try divisors up to "
     "√n only; `Nat.primeFactorsList(n)` is the prime factorization (in increasing order); the largest proper divisor "
     "of `n > 1` is `n / Nat.minFac(n)`. A loop over every number below `n` takes `n` steps."),
    (re.compile(r"\^ \w+ % \w+"),
     "`Refine.powMod(b, e, m)` is `b ** e % m` by repeated squaring (log e steps)."),
    (re.compile(r"List\.range \(\d+ \^ "),
     "Listing every number below `10 ** n` (or `2 ** n`) takes that many steps: count them with a closed form."),
    (re.compile(r"Nat → List \(List \(Nat × Nat\)\)"),
     "`Refine.lexMinWalk(cells, step, val, k)` is the lexicographically least list of values `val` along a walk of "
     "`k` cells (a start in `cells`, each next cell in `step(last)`), found greedily (about k·|cells| steps), not "
     "by listing every walk."),
    (re.compile(r"< \w+\.natAbs \+ \d|\(∃ \w+ ?: ?Nat, \w+ ?= ?\d ?\^ ?\w+\)|∃ \(x : Nat\), \(pow"),
     "A search for an exponent or a root need not go up to the input: `k ** e = m` with `k >= 2` gives "
     "`e <= Nat.log(2, m)`, and `k ** 3 = m` gives `k <= isqrt(m) + 1`."),
]


def efficient_hint(prelude: str) -> List[str]:
    facts = [EFFICIENT_FACT] if ENUMERATES.search(prelude or "") else []
    facts += [fact for pattern, fact in SEARCH_FACTS if pattern.search(prelude or "")]
    return ["", "Efficiency: " + " ".join(facts)] if facts else []


def own_functions(prelude: str) -> List[str]:
    """The functions the specification defines, named: gpt-4.1 rewrote `encodeGroups`, `atMod` and `romanSpec` by hand
    (stepped ranges, loops) where GPT-5.4 called them and was proved at once (HumanEval 033/038/156, 2026-12-28)."""
    names = [item.name for item in defs.read(prelude or "") if isinstance(item, defs.Def)
             and not item.name.endswith(("_precond", "_postcond"))]
    if not names:
        return []
    return ["", "The specification's own functions, which a step may call: "
            + ", ".join(f"`{n}`" for n in names) + "."]


def _examples(shown: List[str]) -> List[str]:
    if not shown:
        return []
    return ["Worked examples: steps from other tasks' derivations whose goals look like this one (for the form of "
            "a good step; this task is different):", *shown, ""]


def _context(task, goal_text: str, failures: List[str]) -> List[str]:
    parts = [f"Task: {task.name}", task.description[:1500].strip(), "",
             "Specification (L_spec):", specification(task.prelude)[-3000:]] + own_functions(task.prelude) \
        + efficient_hint(task.prelude) + [
             "", "Goal:", goal_text]
    if failures:
        parts += ["", "Earlier attempts on this goal were refused:"] + failures[-3:]
    return parts


def joint_prompt(task, goal_text: str, failures: List[str] = (), examples: List[str] = ()) -> str:
    """Workflow ``joint``: choose a law and write it. ``examples``: worked examples (``examples.for_prompt``)."""
    return "\n".join([LAWS, "", EXAMPLE, "", cheatsheet.sheet(), ""] + _examples(list(examples))
                     + _context(task, goal_text, list(failures))
                     + ["", "Your step (one JSON object, nothing else):"])


def selector_prompt(task, goal_text: str, failures: List[str] = (), examples: List[str] = ()) -> str:
    """Workflow ``split``, first call: which law, and how (one sentence). No L_spec is written here."""
    facts = ["Library facts (one library call may make a loop unnecessary):"] + [f"- {f}" for f in cheatsheet.LIBRARY_FACTS]
    return "\n".join([LAWS, "", EXAMPLE, ""] + facts + [""] + _examples(list(examples))
                     + _context(task, goal_text, list(failures)) + [
        "", 'Choose the law for this goal. Answer {"law": "<term|cases|bind|loop>", "plan": "<one sentence: what the '
        'value, condition, intermediate value or loop is>"} and nothing else.'])


def applier_prompt(task, goal_text: str, law: str, plan: Optional[str] = None, failures: List[str] = (),
                   examples: List[str] = ()) -> str:
    """Workflow ``split``, second call: write the chosen law's fields in L_spec."""
    fields = ", ".join(f'"{f}"' for f, _ in steps.fields_for(law))
    return "\n".join([LAWS, "", EXAMPLE, "", cheatsheet.sheet(), ""] + _examples(list(examples))
                     + _context(task, goal_text, list(failures)) + [
        "", f"The law for this goal is `{law}`." + (f" Plan: {plan}" if plan else ""),
        f'Write it: one JSON object {{"law": "{law}", {fields}}} with every expression in L_spec, nothing else.'])


def parse_reply(reply: str) -> dict:
    """The JSON object in a reply (code fences and words around it tolerated); ``StepError`` if there is none."""
    from FormalLLM.lean.agent import extract_json
    found = extract_json(reply)
    if found is None:
        if _cut_off(reply):
            raise steps.StepError("reply", f"your answer stops before its JSON object is closed (after {len(reply)} "
                                           "characters): the reply was cut off; write a shorter step, without "
                                           "explanations, and close every bracket and string")
        raise steps.StepError("reply", "no JSON object found; answer with one JSON object")
    return found


def _cut_off(reply: str) -> bool:
    """A reply that opens a JSON object and never closes it (generation stopped: 4 of the 39 refusals of probe v6)."""
    text = reply.strip()
    start = text.find("{")
    if start < 0:
        return False
    depth, quoted, escaped = 0, False, False
    for ch in text[start:]:
        if quoted:
            escaped, quoted = (not escaped and ch == "\\"), quoted and not (ch == '"' and not escaped)
            continue
        if ch == '"':
            quoted = True
        elif ch in "{[":
            depth += 1
        elif ch in "}]":
            depth -= 1
    return depth > 0 or quoted


def show_step(step: dict) -> str:
    return json.dumps(step, ensure_ascii=False)

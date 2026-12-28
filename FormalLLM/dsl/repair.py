"""Conversions the translator inserts when Lean rejects a step only because Lean distinguishes what Python does not.

L_spec reads like Python, where there is no character type, a string is a sequence of characters, a boolean counts
as 0 or 1, and calling a conversion on a value that already has the target type does nothing. Lean distinguishes
all of these. So a step that is well typed in Python's sense can still be rejected by Lean. When Lean's error names
the term and the two types, and one conversion settles it, the conversion is inserted and the step is checked again.

The repairs are fixed; none of them depends on the task:

* ``list[char]`` where a ``str`` is expected: ``String.mk(x)``; the other way round: ``list(x)``
* a ``char`` where a ``str`` is expected: ``"c"`` for a literal, otherwise ``String.singleton(c)``; a one-character
  ``str`` literal where a ``char`` is expected: ``'c'``; ``[]`` where a ``str`` is expected: ``""``
* a ``bool`` or a statement used as a number: ``(1 if p else 0)``, as Python's ``True + 1 == 2``
* converting to the type the value already has (``to_nat`` of a ``nat``, ``list`` of a list): dropped
* a ``bind`` whose ``prop`` is a value, not a statement, and does not mention the variable: ``var == (value)``

A repair only runs when Lean rejected the step, and its result is checked by Lean again, so a step that type-checks
as written is never changed. The model is told what was read differently (``describe``)."""
import re
from collections import Counter
from typing import Callable, Dict, List, Optional, Tuple

from FormalLLM.dsl import lean_syntax
from FormalLLM.dsl.ast import App, Binder, BinOp, Char, Dot, If, Index, ListLit, Name, Node, Num, Str, UnOp, walk

#: the fields of an engine step that hold Lean expressions (``init`` is a list of them)
EXPR_FIELDS = ("expr", "cond", "prop", "invariant", "guard", "variant", "result", "init")

_TYPES = {"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "ℝ": "Real"}
_NUMBER = {"Nat", "Int", "Rat", "Real", "Float"}
_BOOLISH = {"Bool", "Prop"}
_PROP_OPS = {"=", "≠", "<", ">", "≤", "≥", "∈", "∉", "∧", "∨", "→", "↔", "==", "!=", "∣"}

_MISMATCH = re.compile(r"(?:The argument|Type mismatch)\s+(?P<term>.+?)\s+has type\s+(?P<have>.+?)\s+"
                       r"(?:of sort .+?\s+)?but is expected to have type\s+(?P<want>.+?)"
                       r"(?:\s+of sort .+?)?(?:\s+in the application|\s*$|\s+Note:|\s+Hint:)", re.S)
_FIELD = re.compile(r"does not contain `(?P<type>[\w.]+)\.(?P<field>\w+)`, so it is not possible to project the field "
                    r"`\w+` from an expression\s+(?P<term>.+?)\s+of type `(?P<have>[^`]+)`", re.S)
_SYNTH = re.compile(r"failed to synthesize instance of type class\s+H(?:Add|Sub|Mul|Div|Mod)\s+(\S+)\s+(\S+)")
_INT_INDEX = re.compile(r"failed to synthesize instance of type class\s+GetElem\??\s+\((?:List|Array) [^)]*\)\s+(?:Int|ℤ)\b")

#: a conversion whose target is the type its argument already has, by that type: the field it is called by
_SELF_CONVERSIONS = {"Nat": {"toNat"}, "Int": {"toInt"}, "List": {"toList"}, "String": {"toString"},
                     "Array": {"toArray"}, "Rat": {"toRat"}}


def _type(text: str) -> str:
    text = re.sub(r"\s*:\s*(Type|Sort)\b.*$", "", " ".join(text.split()))         # `ℕ : Type`
    for k, v in _TYPES.items():
        text = re.sub(rf"(?<!\w){k}(?!\w)", v, text)
    return text.strip("`")


def _strip(node: Node) -> Node:
    """The term without the coercions Lean prints and the step did not write (``decide``, ``↑``)."""
    while True:
        if isinstance(node, App) and isinstance(node.fn, Name) and node.fn.id == "decide" and len(node.args) == 1:
            node = node.args[0]
        elif isinstance(node, UnOp) and node.op == "↑":
            node = node.arg
        else:
            return node


def _leaves(node: Node) -> Counter:
    """The names, literals and fields of a term, without namespaces or inserted coercions: the same for a term as
    Lean prints it (``List.filter p l``) and as the step wrote it (``l.filter p``)."""
    out = Counter()
    for n in walk(node):
        if isinstance(n, Name) and n.id != "decide":
            out["n:" + n.id.split(".")[-1]] += 1
        elif isinstance(n, (Num, Str, Char)):
            out[f"{type(n).__name__}:{n.text}"] += 1
        elif isinstance(n, Dot):
            out["n:" + n.field] += 1
        elif isinstance(n, ListLit) and not n.items:
            out["[]"] += 1
    return out


def _rebuild(node: Node, f: Callable[[Node], Node]) -> Node:
    def m(v):
        if isinstance(v, Node):
            return f(v)
        if isinstance(v, list):
            return [m(x) for x in v]
        if isinstance(v, tuple):
            return tuple(m(x) for x in v)
        return v
    return type(node)(**{k: m(v) for k, v in vars(node).items()})


class _Matcher:
    """Replaces the largest sub-terms whose leaves are ``key`` (outermost first), counting them across the fields of a
    step; ``only``: replace just the occurrence with that number (the others keep their type)."""

    def __init__(self, key: Counter, new: Callable[[Node], Node], only: Optional[int] = None):
        self.key, self.new, self.only, self.seen = key, new, only, 0

    def __call__(self, node: Node) -> Tuple[Node, int]:
        replaced = 0

        def go(n: Node) -> Node:
            nonlocal replaced
            if _leaves(n) == self.key:
                k, self.seen = self.seen, self.seen + 1
                if self.only is None or self.only == k:
                    replaced += 1
                    return self.new(n)
                return n
            return _rebuild(n, go)
        return go(node), replaced


def _boolish(node: Node) -> bool:
    node = _strip(node)
    return ((isinstance(node, BinOp) and node.op in _PROP_OPS) or (isinstance(node, UnOp) and node.op == "¬")
            or (isinstance(node, Binder) and node.kind in ("∀", "∃"))
            or (isinstance(node, Name) and node.id in ("true", "false", "True", "False")))


def _as_number(node: Node) -> Node:
    return If(node, Num("1"), Num("0"))


def _conversion(have: str, want: str, term: Node) -> Optional[Callable[[Node], Node]]:
    """The conversion from ``have`` to ``want`` that Python would not need, or None."""
    if have == "List Char" and want == "String":
        return lambda n: App(Name("String.mk"), [n])
    if have == "String" and want == "List Char":
        return lambda n: Dot(n, "toList")
    if have == "Char" and want == "String":
        return lambda n: Str(n.text) if isinstance(n, Char) else App(Name("String.singleton"), [n])
    if have == "String" and want == "Char" and isinstance(term, Str) and len(term.text) == 1:
        return lambda n: Char(n.text) if isinstance(n, Str) else n
    if have.startswith("List") and want == "String" and isinstance(term, ListLit) and not term.items:
        return lambda n: Str("")
    if have in _BOOLISH and want in _NUMBER:
        return _as_number
    if have == "Int" and want == "Nat":          # an index or a variant counted with an `int` (gpt-4.1, 2026-12-28)
        return lambda n: App(Name("Int.toNat"), [n])
    return None


def _is_none(node: Node) -> bool:
    return isinstance(node, Name) and node.id in ("none", "Option.none")


def _optional_branches(t: Node) -> Tuple[Node, int]:
    """`if c then v else none` (Python's `v if c else None`): the value branch read as `some v`."""
    count = 0

    def go(n: Node) -> Node:
        nonlocal count
        n = _rebuild(n, go)
        if isinstance(n, If) and _is_none(n.then) != _is_none(n.other):
            branch = n.other if _is_none(n.then) else n.then
            if not (isinstance(branch, App) and isinstance(branch.fn, Name) and branch.fn.id in ("some", "Option.some")):
                count += 1
                wrapped = App(Name("some"), [branch])
                return If(n.cond, n.then, wrapped, n.hyp) if _is_none(n.then) else If(n.cond, wrapped, n.other, n.hyp)
        return n
    return go(t), count


def _apply(step: dict, change: Callable[[Node], Tuple[Node, int]]) -> Tuple[dict, List[str]]:
    """``change`` applied to every expression field of ``step``: the new step and the fields that changed."""
    out, changed = dict(step), []

    def one(text: str) -> Tuple[str, bool]:
        try:
            tree = lean_syntax.parse(text)
        except Exception:
            return text, False
        new, count = change(tree)
        return (lean_syntax.show(new), True) if count else (text, False)

    for field in EXPR_FIELDS:
        if field not in step:
            continue
        if field == "init":
            values = [one(v) for v in step["init"]]
            if any(c for _, c in values):
                out["init"] = [v for v, _ in values]
                changed.append("init")
        elif isinstance(step[field], str):
            out[field], c = one(step[field])
            if c:
                changed.append(field)
    return out, changed


def repairs(step: dict, error: str) -> List[Tuple[dict, str]]:
    """The repaired steps Lean's ``error`` suggests for the engine step ``step`` (Lean text), each with what was
    changed (one line); empty when no repair applies. Each candidate is to be checked again."""
    found: List[Tuple[dict, str]] = []
    if step.get("law") == "bind" and re.search(r"expected to have type\s+Prop|H\w+ \S+ \S+ Prop|\bProp of sort", error):
        try:
            tree = lean_syntax.parse(step["prop"])
            mentions = any(isinstance(n, Name) and n.id == step["var"] for n in walk(tree))
        except Exception:
            mentions = True
        if not mentions and not _boolish(tree):
            found.append(({**step, "prop": lean_syntax.show(BinOp("=", Name(step["var"]), tree))},
                          "the bind's prop is a value, read as `var == (value)`"))
    m = _MISMATCH.search(error)
    if m:
        have, want = _type(m["have"]), _type(m["want"])
        try:
            term = _strip(lean_syntax.parse(" ".join(m["term"].split())))
        except Exception:
            term = None
        convert = _conversion(have, want, term) if term is not None else None
        if convert:
            key = _leaves(term)
            every = _Matcher(key, convert)
            new, changed = _apply(step, every)
            if changed:
                found.append((new, f"a {have} where a {want} is expected: converted"))
            if every.seen > 1:                             # or only one of them (the others may need their type)
                for k in range(min(every.seen, 6)):
                    new, changed = _apply(step, _Matcher(key, convert, only=k))
                    if changed:
                        found.append((new, f"a {have} where a {want} is expected: converted (one occurrence)"))
    m = _FIELD.search(error)
    if m and m["field"] in _SELF_CONVERSIONS.get(_type(m["have"]).split()[0], ()):
        field = m["field"]

        def drop(t: Node) -> Tuple[Node, int]:
            count = 0

            def go(n: Node) -> Node:
                nonlocal count
                if isinstance(n, Dot) and n.field == field:
                    try:
                        same = _leaves(n.obj) == _leaves(_strip(lean_syntax.parse(" ".join(m["term"].split()))))
                    except Exception:
                        same = False
                    if same:
                        count += 1
                        return go(n.obj)
                return _rebuild(n, go)
            return go(t), count
        new, changed = _apply(step, drop)
        if changed:
            found.append((new, f"`{field}` of a value that already has that type: dropped"))
    if _MISMATCH.search(error) and re.search(r"(?:The argument|Type mismatch)\s+none\s+has type\s+Option", error):
        new, changed = _apply(step, _optional_branches)
        if changed:
            found.append((new, "`v if c else None`: the value read as `some(v)`"))
    ints = [v[0] for v in step.get("state") or [] if isinstance(v, (list, tuple)) and len(v) > 1
            and _type(str(v[1])) == "Int"]
    if _INT_INDEX.search(error):                 # a list indexed by an `int`
        def to_nat(every: bool) -> Callable[[Node], Tuple[Node, int]]:
            def change(t: Node) -> Tuple[Node, int]:
                count = 0

                def go(n: Node) -> Node:
                    nonlocal count
                    n = _rebuild(n, go)
                    if isinstance(n, Index) and (every or any(isinstance(x, Name) and x.id in ints for x in walk(n.idx))) \
                            and not (isinstance(n.idx, App) and isinstance(n.idx.fn, Name)
                                     and n.idx.fn.id == "Int.toNat"):
                        count += 1
                        return Index(n.obj, App(Name("Int.toNat"), [n.idx]), n.kind)
                    return n
                return go(t), count
            return change
        new, changed = _apply(step, to_nat(False)) if ints else (step, [])
        if changed:                              # by a state variable declared `int`
            found.append((new, "a list index that is an `int`: converted with `to_nat`"))
        else:                                    # by a bound variable compared with one (gpt-4.1, he_135, 2026-12-29:
            new, changed = _apply(step, to_nat(True))     # `forall j: res < j < i ==> arr[j - 1] <= arr[j]`, res int)
            if changed:
                found.append((new, "a list index that is an `int`: converted with `to_nat`"))
    m = _SYNTH.search(error)
    if m and ({_type(m[1]), _type(m[2])} & _BOOLISH) and ({_type(m[1]), _type(m[2])} & _NUMBER):
        def wrap(t: Node) -> Tuple[Node, int]:
            count = 0

            def go(n: Node) -> Node:
                nonlocal count
                n = _rebuild(n, go)
                if isinstance(n, BinOp) and n.op in ("+", "-", "*", "/", "%"):
                    parts = []
                    for side in (n.left, n.right):
                        if _boolish(side):
                            count += 1
                            side = _as_number(side)
                        parts.append(side)
                    return BinOp(n.op, *parts)
                return n
            return go(t), count
        new, changed = _apply(step, wrap)
        if changed:
            found.append((new, "a statement used as a number: read as `(1 if p else 0)`"))
    return found


def describe(before: dict, after: dict, to_lspec: Callable[[str], str]) -> str:
    """What the translator read differently, in L_spec, for the model."""
    lines = []
    for field in EXPR_FIELDS:
        if before.get(field) != after.get(field):
            if field == "init":
                for k, (a, b) in enumerate(zip(before["init"], after["init"])):
                    if a != b:
                        lines.append(f"  initial value {k + 1}: {to_lspec(b)}")
            else:
                lines.append(f"  {field}: {to_lspec(after[field])}")
    return "\n".join(lines)


# --- the written text, before translation ------------------------------------------------------------------------------

def _closing_typo(text: str) -> Optional[str]:
    """``}`` typed for ``)``: only when the text has no ``{`` at all (so a ``}`` closes nothing else) and the counts
    say each ``}`` closes an open ``(`` (he_070: ``range(n).map(lambda k: ... }``)."""
    if "}" not in text or "{" in text or text.count("(") != text.count(")") + text.count("}"):
        return None
    return text.replace("}", ")")


#: Lean's application written in L_spec: a method with one atomic argument after a space (`o.getD 0`, `o.getD nums[0]`,
#: gpt-5.4-mini on Verina, 2026-11-13), at the end of the text or before a closing bracket or comma
_METHOD_ARG = re.compile(r"""(\.[A-Za-z_]\w*\??)[ \t]+(-?\d+(?:\.\d+)?|\(-\d+\)|"[^"]*"|'[^']*'|[A-Za-z_]\w*(?:\[[^\[\]]*\])?)(?=\s*(?:$|[),\]]|(?:then|else|and|or)\b|(?:===|==>|==|!=|<=|>=|\+\+|[*+/%<>-])(?!>)))""")
#: (also before a binary operator, since application binds tighter: `Nat.sqrt n * Nat.sqrt n`; gpt-oss-120b, Verina
#: basic_48, 2026-11-19)
#: a function name, a space, then `(`: `decide (x)` for `decide(x)`; L_spec keywords that take a parenthesis are kept
_NAME_SPACE_PAREN = re.compile(r"(?<![\w.])([A-Za-z_]\w*)[ \t]+\(")
_KEYWORDS = {"in", "not", "and", "or", "if", "then", "else", "exists", "forall", "lambda", "return", "as", "is", "for"}


def _juxtaposed(text: str) -> Optional[str]:
    """Lean's `f x` / `x.m a` in L_spec text, rewritten as a call; ``None`` if there is none."""
    out = _METHOD_ARG.sub(lambda m: f"{m.group(1)}({m.group(2)})", text)
    out = _NAME_SPACE_PAREN.sub(lambda m: m.group(0) if m.group(1) in _KEYWORDS else f"{m.group(1)}(", out)
    return out if out != text else None


#: Lean's `fun a b =>` parameters in an L_spec lambda: `lambda acc x:` / `lambda acc x =>` for `lambda acc, x:`
#: (gpt-oss-120b, Verina 2026-11-15)
_LAMBDA_SPACED = re.compile(r"\blambda((?:[ \t]+[A-Za-z_]\w*){2,})[ \t]*(?::|=>|,)|\blambda([ \t]+[A-Za-z_]\w*)[ \t]*=>")


def _lambda_params(text: str) -> Optional[str]:
    out = _LAMBDA_SPACED.sub(lambda m: "lambda " + ", ".join((m.group(1) or m.group(2)).split()) + ":", text)
    return out if out != text else None


#: a method, a space, then its parenthesised argument: `nums.find? (lambda x: ...)` for `nums.find?(...)`
_METHOD_SPACE_PAREN = re.compile(r"(\.[A-Za-z_]\w*\??)[ \t]+\(")


def _method_space(text: str) -> Optional[str]:
    """In Lean `x.m (a, b)` passes one pair: a top-level comma inside keeps the tuple, `x.m((a, b))` (gpt-oss-120b, Verina
    advanced_10, 2026-11-16: `.getD (0, 0).2` had become `.getD(0, 0).2`, two arguments)."""
    out, k = [], 0
    for m in _METHOD_SPACE_PAREN.finditer(text):
        if m.start() < k:
            continue
        depth, j, comma = 0, m.end() - 1, False
        while j < len(text):
            if text[j] in "([{":
                depth += 1
            elif text[j] in ")]}":
                depth -= 1
                if depth == 0:
                    break
            elif text[j] == "," and depth == 1:
                comma = True
            j += 1
        if j >= len(text):
            continue
        inner = text[m.end() - 1:j + 1]
        if re.match(r"\(\s*lambda\b", inner):             # `x.foldl (lambda a, b: ...)`: the comma is the lambda's
            comma = False
        out.append(text[k:m.start()] + m.group(1) + ("(" + inner + ")" if comma else inner))
        k = j + 1
    new = "".join(out) + text[k:]
    return new if new != text else None


#: Lean's quantifier with a comma, `forall j < i, p` / `exists e, p` / `forall (x) in l, p`, for L_spec's `forall j < i: p`
#: (not the L_spec name list `exists j, k: p`)
_QUANT_COMMA = re.compile(r"\b(forall|exists)[ \t]+(\(?[A-Za-z_]\w*\)?(?:[ \t]*(?:<|<=|in|:)[ \t]*(?:\[[^\]]*\]|[^:,()\[\]])+?)?)[ \t]*,(?![ \t]*[A-Za-z_]\w*(?:[ \t]*,[ \t]*[A-Za-z_]\w*)*[ \t]*:(?!=))")


def _quantifier_comma(text: str) -> Optional[str]:
    def one(m):
        binder = m.group(2).replace("(", "").replace(")", "").strip()
        return f"{m.group(1)} ({binder}):" if re.fullmatch(r"\w+[ 	]*:[ 	]*.+", binder) else f"{m.group(1)} {binder}:"
    out = _QUANT_COMMA.sub(one, text)
    return out if out != text else None


#: a call followed by one more atomic argument, `xs.foldl(f) 0` for `xs.foldl(f, 0)` (gpt-oss-120b, Verina 2026-11-15)
_CALL_THEN_ATOM = re.compile(r"[ \t]+(-?\d+(?:\.\d+)?|\(-\d+\)|\[\]|[A-Za-z_]\w*)(?=\s*(?:$|[),\];]))")


def _call_then_arg(text: str) -> Optional[str]:
    out, k = [], 0
    for m in re.finditer(r"\.[A-Za-z_]\w*\??\(", text):
        if m.start() < k:
            continue
        depth, j = 0, m.end() - 1
        while j < len(text):
            depth += {"(": 1, ")": -1}.get(text[j], 0)
            if depth == 0:
                break
            j += 1
        if j >= len(text):
            return None
        atom = _CALL_THEN_ATOM.match(text, j + 1)
        if atom and atom.group(1) not in _KEYWORDS:
            out.append(text[k:j] + ", " + atom.group(1) + ")")
            k = atom.end()
            continue
        # a parenthesised argument after the call, `xs.foldl(f) (xs[0])` (gpt-oss-120b, Verina advanced_44, 2026-11-16),
        # when it ends the expression or a call argument
        paren = re.match(r"[ \t]+\(", text[j + 1:])
        if paren:
            p = j + 1 + paren.end() - 1
            depth, q = 0, p
            while q < len(text):
                depth += {"(": 1, ")": -1}.get(text[q], 0)
                if depth == 0:
                    break
                q += 1
            if q < len(text) and re.match(r"\s*(?:$|[),\];])", text[q + 1:]):
                out.append(text[k:j] + ", " + text[p + 1:q].strip() + ")")
                k = q + 1
    if not out:
        return None
    return "".join(out) + text[k:]


#: a lone `=` (not `==`, `<=`, `>=`, `!=`, `:=`, `=>`, `==>`, `<==>`) outside a `let x = v;` binding: Lean's equality
#: for L_spec's `==` (gpt-oss-120b, Verina advanced_11, 2026-11-15: `cnt = len(...)` in an invariant)
_LONE_EQ = re.compile(r"(?<![=<>!:])=(?![=>])")
#: (`let rec f(x: T) (y: U): R =` too: gpt-oss-120b, Verina advanced_24, 2026-11-16)
_LET_EQ = re.compile(r"\blet[ \t]+(?:rec[ \t]+)?[A-Za-z_]\w*'*(?:[ \t]*\([^()=;]*\))*(?:[ \t]*:[ \t]*[^=;]+?)?[ \t]*=(?![=>])")


#: Lean's application `f x` of a function the same text declares (`let rec f(...)`): `f(x)`; only for those names, whose
#: arguments can be nothing else (gpt-oss-120b, Verina advanced_24: `subsequences xs'`, `isStrictlyIncreasing l`)
def _local_application(text: str) -> Optional[str]:
    names = re.findall(r"\blet[ \t]+rec[ \t]+([A-Za-z_]\w*)", text)
    if not names:
        return None
    # every argument: an atom (name, number) or a bracketed group, separated by spaces, so `cnt m 0`, `cnt (m / p) (e + 1)`
    # and `cnt(m / p) (e + 1)` all become `cnt(m, 0)` / `cnt(m / p, e + 1)` (gpt-oss-120b, Verina advanced_10)
    head = re.compile(r"(?<![\w.])(" + "|".join(map(re.escape, names)) + r")\b")
    atom = re.compile(r"-?\d+|[A-Za-z_]\w*'*(?:\.\w+)*")
    stop = _KEYWORDS | {"with", "else", "then", "rec"}

    def group(j: int) -> int:
        depth = 0
        for k in range(j, len(text)):
            depth += text[k] in "([{"
            depth -= text[k] in ")]}"
            if depth == 0:
                return k + 1
        return -1

    out, k = [], 0
    for m in head.finditer(text):
        if m.start() < k or re.match(r"[ \t]*(?:\(|[A-Za-z_]\w*)?[^()]*?\)?[ \t]*(?::=|=(?!=)|:[^=])", text[m.end():]) \
                and re.search(r"\blet[ \t]+rec[ \t]+$", text[:m.start()]):
            continue                                       # the declaration itself
        args, j = [], m.end()
        while True:
            sp = re.match(r"[ \t]*", text[j:]).end()
            p = j + sp
            if p < len(text) and text[p] == "(" and (sp or not args):
                end = group(p)
                if end < 0:
                    break
                args.append(text[p + 1:end - 1].strip())
                j = end
                continue
            a = atom.match(text, p) if sp else None
            if a and a.group(0) not in stop:
                args.append(a.group(0))
                j = a.end()
                continue
            break
        if not args or (len(args) == 1 and text[m.end()] == "("):
            continue                                       # already `f(x)`
        out.append(text[k:m.start()] + f"{m.group(1)}({', '.join(args)})")
        k = j
    new = "".join(out) + text[k:]
    return new if new != text else None


def _single_eq(text: str) -> Optional[str]:
    lets = [m.end() - 1 for m in _LET_EQ.finditer(text)]
    out = _LONE_EQ.sub(lambda m: m.group(0) if m.start() in lets else "==", text)
    return out if out != text else None


#: a cast written `x as nat` (gpt-oss-120b, Verina advanced_23: a variant `m as nat`) for `to_nat(x)`
_AS_NAT = re.compile(r"(\((?:[^()]|\([^()]*\))*\)|[A-Za-z_]\w*(?:\.\w+)*)[ \t]+as[ \t]+nat\b")


def _as_nat(text: str) -> Optional[str]:
    out = _AS_NAT.sub(lambda m: f"to_nat({m.group(1)})", text)
    return out if out != text else None


#: a cast `x as int` outside brackets (the parser reads `as` only in `(x as int)`; gpt-oss-120b, Verina basic_37,
#: 2026-11-19: `if res == -1 then i as int else res`, 4 times): the cast of the atom before it, bracketed
_AS_TYPE = re.compile(r"(\((?:[^()]|\([^()]*\))*\)|[A-Za-z_]\w*(?:\.\w+|\[[^\[\]]*\])*)[ \t]+as[ \t]+(int|rat|real|float)\b")


def _as_type(text: str) -> Optional[str]:
    def one(m):
        before, after = text[:m.start()].rstrip(), text[m.end():].lstrip()
        if before.endswith("(") and after.startswith(")"):
            return m.group(0)                             # already `(x as int)`
        return f"({m.group(1)} as {m.group(2)})"
    out = _AS_TYPE.sub(one, text)
    return out if out != text else None


#: Lean's `l[i]!` (gpt-oss-120b, Verina basic_19, 2026-11-19): in L_spec `l[i]` is already Lean's `l[i]!`
_BANG_INDEX = re.compile(r"\]!(?!=)")


def _bang_index(text: str) -> Optional[str]:
    out = _BANG_INDEX.sub("]", text)
    return out if out != text else None


#: `let x = v in body` (ML/Haskell; gpt-oss-120b, Verina advanced_10, 2026-11-16, four times) for `let x = v; body`:
#: the first `in` after the value at bracket depth 0, unless a `;` comes first
_LET = re.compile(r"\blet\b")
_IN = re.compile(r"\bin\b")


def _let_in(text: str) -> Optional[str]:
    """Inner lets first, so `let f = (let r = v in r) in body` and `let rec f(x) := match ... => let r = v in e in body`
    give each `let` its own `in`: the first one at depth 0 after its value not already taken by a let inside it."""
    taken = set()
    for m in reversed(list(_LET.finditer(text))):
        eq = text.find("=", m.end())
        if eq < 0:
            continue
        depth, j = 0, eq + 1
        while j < len(text):
            c = text[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
                if depth < 0:
                    break
            elif depth == 0 and c == ";":
                break
            elif (depth == 0 and c == "i" and j not in taken and _IN.match(text, j)
                  and (j == 0 or not (text[j - 1].isalnum() or text[j - 1] == "_"))):
                if ";" not in text[j:]:             # `let b = x in l; b` is membership
                    taken.add(j)
                break
            j += 1
    if not taken:
        return None
    out = list(text)
    for j in taken:
        out[j:j + 2] = [";", ""]
    return "".join(out)


#: Lean's constructor application `some x` for `some(x)` (gpt-oss-120b, Verina advanced_12, 2026-11-16)
_SOME_ARG = re.compile(r"\bsome[ \t]+(-?\d+|[A-Za-z_]\w*(?:\.\w+)*|\((?:[^()]|\([^()]*\))*\))(?![\w(\[])")


def _some_arg(text: str) -> Optional[str]:
    out = _SOME_ARG.sub(lambda m: f"some({m.group(1)})", text)
    return out if out != text else None


#: Lean's spaced binder names `exists j k: p` for `exists j, k: p` (gpt-oss-120b, Verina advanced_12)
_SPACED_BINDERS = re.compile(r"\b(forall|exists)((?:[ \t]+[A-Za-z_]\w*){2,})[ \t]*:")
_BINDER_WORDS = {"in", "and", "or", "not", "if", "else", "for", "lambda", "let"}


def _spaced_binders(text: str) -> Optional[str]:
    def one(m):
        names = m.group(2).split()
        return m.group(0) if _BINDER_WORDS & set(names) else f"{m.group(1)} {', '.join(names)}:"
    out = _SPACED_BINDERS.sub(one, text)
    return out if out != text else None


#: `forall x in <bound with calls>, body` (Lean's comma; the regex above takes no bracket in the bound): the first `,` at
#: depth 0 after the bound, unless a `:` comes first (gpt-oss-120b, Verina advanced_24, 2026-11-16)
_BOUNDED_HEAD = re.compile(r"\b(?:forall|exists)[ \t]+[A-Za-z_]\w*[ \t]*(?:\bin\b|<=|<)")


def _bounded_comma(text: str) -> Optional[str]:
    out = list(text)
    for m in _BOUNDED_HEAD.finditer(text):
        depth, j = 0, m.end()
        while j < len(text):
            c = text[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
                if depth < 0:
                    break
            elif depth == 0 and c == ":":
                break
            elif depth == 0 and c == ",":
                if not re.match(r"[ \t]*[A-Za-z_]\w*(?:[ \t]*,[ \t]*[A-Za-z_]\w*)*[ \t]*:(?!=)", text[j + 1:]):
                    out[j] = ":"
                break
            elif depth == 0 and text.startswith("==>", j):
                # `forall j < n ==> p`: the binder has no `:`, so it cannot be read another way (gpt-oss-120b, Verina
                # advanced_67, 2026-11-18 and 2026-11-19, in 4 invariants)
                out[j], out[j + 1], out[j + 2] = ":", "", ""
                k = j
                while k > m.end() and text[k - 1] in " \t":
                    out[k - 1], k = "", k - 1
                break
            j += 1
    new = "".join(out)
    return new if new != text else None


#: `let x = v; in body`, both separators (gpt-oss-120b, Verina advanced_24)
_SEMI_IN = re.compile(r";[ \t]*\bin\b")


def _semicolon_in(text: str) -> Optional[str]:
    out = _SEMI_IN.sub(";", text)
    return out if out != text else None


#: `len` as a variable name (`lambda len: xs.take(len)`, copied from a specification): the built-in is always called,
#: `len(...)`, so a bare `len` is the variable, written `` `len` `` (gpt-oss-120b, Verina advanced_44, 2026-11-16)
_LEN_BOUND = re.compile(r"\blambda\b[^:]*?(?<![\w`])len(?![\w`])[^:]*:")
_LEN_BARE = re.compile(r"(?<![\w`.])len(?![\w`])(?!\s*\()")


def _len_variable(text: str) -> Optional[str]:
    if not _LEN_BOUND.search(text):
        return None
    out = _LEN_BARE.sub("`len`", text)
    return out if out != text else None


#: brackets left open at the end of the text, closed there (gpt-oss-120b, Verina advanced_24, 2026-11-16: a term starting
#: `(` and never closed, twice); only when every closing bracket matches an opening one
def _missing_close(text: str) -> Optional[str]:
    """Only the opening `(` of the whole text left unclosed (closing it elsewhere would change the meaning: gpt-oss-120b,
    Verina advanced_44, a `)` missing in the middle had been closed at the end)."""
    stack, pairs = [], {")": "(", "]": "[", "}": "{"}
    start = len(text) - len(text.lstrip())
    for k, c in enumerate(text):
        if c in "([{":
            stack.append((c, k))
        elif c in pairs:
            if not stack or stack[-1][0] != pairs[c]:
                return None
            stack.pop()
    if "{" in text or [k for _, k in stack] != [start] or text[start] != "(":
        return None
    return text.rstrip() + ")"


_TEXT_FIXES = ((_closing_typo, "`}` read as `)`"), (_missing_close, "a bracket left open closed at the end"),
               (_len_variable, "a variable named `len` read as `` `len` ``"),
               (_semicolon_in, "`; in` read as `;`"),
               (_let_in, "`let x = v in body` read as `let x = v; body`"),
               (_bounded_comma, "`forall x in l, p` (or `==> p`) read as `forall x in l: p`"),
               (_local_application, "Lean's `f x` (a `let rec` function) read as `f(x)`"),
               (_some_arg, "Lean's `some x` read as `some(x)`"),
               (_spaced_binders, "Lean's `exists j k: p` read as `exists j, k: p`"),
               (_single_eq, "Lean's `=` read as `==`"),
               (_as_nat, "`x as nat` read as `to_nat(x)`"),
               (_as_type, "`x as int` read as `(x as int)`"),
               (_bang_index, "Lean's `l[i]!` read as `l[i]`"),
               (_lambda_params, "Lean's `fun a b` read as `lambda a, b`"),
               (_method_space, "`x.m (y)` read as `x.m(y)`"),
               (_quantifier_comma, "Lean's `forall x, p` read as `forall x: p`"),
               (_call_then_arg, "an argument after a call read as its last argument"),
               (_juxtaposed, "Lean's `f x` read as the call `f(x)`"))


def _fix_text(value: str) -> Tuple[str, List[str]]:
    why = []
    for fix, label in _TEXT_FIXES:
        new = fix(value)
        if new is not None:
            value, why = new, why + [label]
    return value, why


def text_repairs(written: dict) -> Optional[Tuple[dict, str]]:
    """A step whose L_spec text does not parse, with an unambiguous typo corrected (the step is then translated and
    checked as usual); ``None`` if there is none."""
    fixed, changed, labels = dict(written), [], []
    for field in EXPR_FIELDS:
        value = written.get(field)
        if isinstance(value, str):
            new, why = _fix_text(value)
            if why:
                fixed[field] = new
                changed.append(field)
                labels += [w for w in why if w not in labels]
    if isinstance(written.get("state"), list):
        state = []
        for entry in written["state"]:
            if isinstance(entry, list) and len(entry) == 3 and isinstance(entry[2], str):
                new, why = _fix_text(entry[2])
                if why:
                    entry = [entry[0], entry[1], new]
                    changed.append(f"initial value of {entry[0]}")
                    labels += [w for w in why if w not in labels]
            state.append(entry)
        fixed["state"] = state
    if not changed:
        return None
    return fixed, "; ".join(labels) + " in " + ", ".join(changed)

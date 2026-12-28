"""L_spec: the printer, the parser and the step translation, without Lean (the Lean checks are the benchmarks
``lspec_steps.py``, ``lspec_equiv.py`` and ``lspec_specs.py``)."""
import re

import pytest

from FormalLLM.dsl import feedback, lean_syntax, lspec_syntax, steps


def to_lspec(lean: str) -> str:
    return lspec_syntax.show(lean_syntax.parse(lean))


def round_trip(lean: str) -> str:
    return lean_syntax.show(lspec_syntax.parse(to_lspec(lean)))


# --- printing ------------------------------------------------------------------------------------------------------

@pytest.mark.parametrize("lean, spec", [
    ("i ≤ l.length ∧ s = (l.take i).sum", "i <= len(l) and s == sum(l[:i])"),
    ("a - b - c", "a - b - c"),
    ("a - (b - c)", "a - (b - c)"),
    ("(a ∧ b) ∧ c", "(a and b) and c"),
    ("a ∧ b ∧ c", "a and b and c"),
    ("(a ∨ b) ∧ c", "(a or b) and c"),
    ("a + b * c", "a + b * c"),
    ("(a + b) * c", "(a + b) * c"),
    ("2 ^ 3 ^ 2", "2 ** 3 ** 2"),
    ("(2 ^ 3) ^ 2", "(2 ** 3) ** 2"),
    ("decide (a < b)", "bool(a < b)"),
    ("toString n", "str(n)"),
    ("(x : Bool) = true", "(x as bool) == True"),
])
def test_printer(lean, spec):
    assert to_lspec(lean) == spec


@pytest.mark.parametrize("lean", [
    "a - b - c", "a - (b - c)", "(a ∧ b) ∧ c", "a ∧ b ∧ c", "(a ∨ b) ∧ c", "a → b → c", "(a → b) → c",
    "a ↔ b ∧ c", "(a ↔ b) ∧ c", "¬ a ∧ b", "¬ (a ∧ b)", "2 ^ 3 ^ 2", "(2 ^ 3) ^ 2", "a :: b ++ c",
    "decide (a < b) && c", "(fun x => x + 1) 2", "∀ i < n, l[i]! ≥ 0", "∃ k, k ≤ i ∧ (l.take k).sum < 0",
])
def test_round_trip_keeps_the_tree(lean):
    """Lean -> L_spec -> Lean gives the same tree (the printer's parentheses are exactly the needed ones)."""
    assert lean_syntax.parse(round_trip(lean)) == lean_syntax.parse(lean)


def test_bool_type_and_conversion_read_back():
    assert lean_syntax.show(lspec_syntax.parse("bool")) == "Bool"
    assert lean_syntax.show(lspec_syntax.parse("bool(a < b)")) == "decide (a < b)"
    assert lean_syntax.show(lspec_syntax.parse("str")) == "String"


# --- steps ---------------------------------------------------------------------------------------------------------

LOOP = {"law": "loop", "state": [["i", "Nat"], ["s", "Int"]], "init": ["0", "0"],
        "invariant": "i ≤ l.length ∧ s = (l.take i).sum", "guard": "i < l.length", "variant": "l.length - i",
        "result": "s"}


def test_step_round_trip():
    written = steps.from_engine(LOOP)
    assert written["state"] == [["i", "nat", "0"], ["s", "int", "0"]]
    back = steps.to_engine(written)
    assert lean_syntax.parse(back["invariant"]) == lean_syntax.parse(LOOP["invariant"])
    assert back["state"] == [["i", "Nat"], ["s", "Int"]] and back["init"] == ["0", "0"]


@pytest.mark.parametrize("step, field", [
    ({"law": "term"}, "expr"),
    ({"law": "loopy", "expr": "0"}, "law"),
    ({"law": "term", "expr": "a +"}, "expr"),
    ({"law": "bind", "var": "2x", "type": "int", "prop": "True"}, "var"),
    ({"law": "loop", "state": [["i", "nat"]], "invariant": "true_prop", "guard": "False", "variant": "0",
      "result": "0"}, "state[0]"),
])
def test_step_errors_name_the_field(step, field):
    with pytest.raises(steps.StepError) as caught:
        steps.to_engine(step)
    assert caught.value.field == field


def test_fields_for_unknown_law():
    with pytest.raises(steps.StepError):
        steps.fields_for("induction")


# --- goals ---------------------------------------------------------------------------------------------------------

class Goal:                                       # the fields of ``laws.Goal`` that rendering reads
    def __init__(self, ctx, hyps, ret, post):
        self.ctx, self.hyps, self.ret, self.post = ctx, hyps, ret, post


def test_goal_in_lspec_and_back():
    goal = Goal((("l", "List Int"),), (("h", "l ≠ []"),), "Int", "⟪r⟫ = l.sum")
    shown = steps.goal_to_lspec(goal)
    assert shown["find"] == ["result", "int"] and shown["such_that"] == "result == sum(l)"
    binders, statement = steps.goal_from_lspec(shown)
    assert binders == "(l : List Int) (h : l ≠ [])" and statement == "∃ result : Int, result = l.sum"


def test_loop_body_goal_names_the_next_state():
    post = ("(fun (i : Nat) (s : Int) => i ≤ n ∧ s = i) (⟪r⟫).1 (⟪r⟫).2 ∧ "
            "(fun (i : Nat) (s : Int) => n - i) (⟪r⟫).1 (⟪r⟫).2 < (n - i)")
    goal = Goal((("n", "Nat"), ("i", "Nat"), ("s", "Int")), (), "Nat × Int", post)
    shown = steps.goal_to_lspec(goal, ["i", "s"])
    assert shown["find"][0] == "(i_next, s_next)"
    assert shown["such_that"] == "(i_next <= n and s_next == i_next) and n - i_next < n - i"
    _, statement = steps.goal_from_lspec(shown)
    assert "result.1" in statement and "i_next" not in statement


def test_result_name_avoids_names_in_use():
    goal = Goal((("result", "Nat"),), (), "Nat", "⟪r⟫ = result")
    assert steps.result_name(goal) == "result_"


# --- feedback ------------------------------------------------------------------------------------------------------

def test_recipient():
    assert feedback.recipient(feedback.UNREADABLE, 1) == "applier"
    assert feedback.recipient(feedback.FALSE, 1) == "applier"
    assert feedback.recipient(feedback.UNPROVED, 1) == "selector"
    assert feedback.recipient(feedback.FALSE, 2) == "selector"


# --- what models actually write ------------------------------------------------------------------------------------

def test_json_values_are_accepted():
    back = steps.to_engine({"law": "loop", "state": [["i", "nat", 0], ["found", "bool", False], ["acc", "list[int]", []]],
                            "invariant": "i <= len(l)", "guard": "i < len(l)", "variant": "len(l) - i",
                            "result": "found"})
    assert back["init"] == ["0", "false", "[]"]


def test_bind_with_a_value():
    back = steps.to_engine({"law": "bind", "var": "m", "type": "rat", "value": "sum(l) / (len(l) as rat)"})
    assert lean_syntax.parse(back["prop"]) == lean_syntax.parse("m = (l.sum / (l.length : Rat))")


def test_lean_style_let_and_python_map_filter():
    assert lean_syntax.show(lspec_syntax.parse("let s := len(l); s + 1")) == lean_syntax.show(
        lspec_syntax.parse("let s = len(l); s + 1"))
    assert lean_syntax.show(lspec_syntax.parse("map(lambda x: x + 1, l)")) == "l.map (fun x => x + 1)"
    assert lean_syntax.show(lspec_syntax.parse("filter(lambda x: x > 0, l)")) == "l.filter (fun x => x > 0)"


def test_lean_error_in_lspec_names():
    assert feedback.lean_error("type mismatch: Nat expected, List.length l") == "type mismatch: nat expected, len l"


@pytest.mark.parametrize("spec, lean", [
    ("[x * 2 for x in l if x > 0]", "(l.filter (fun x => x > 0)).map (fun x => x * 2)"),
    ("[x for x in l if x > 0]", "l.filter (fun x => x > 0)"),
    ("sum(x * x for x in l)", "(l.map (fun x => x * x)).sum"),
    ("any(x < 0 for x in l)", "l.any (fun x => x < 0)"),
    ("range(2, n)", "List.range' 2 (n - 2)"),
    ("l[-1]", "l[l.length - 1]!"),
    ("l[:-1]", "l.take (l.length - 1)"),
    ("l[1:3]", "(l.drop 1).take (3 - 1)"),
    ("l[::-1]", "l.reverse"),
    ("0 <= i < len(l)", "(0 ≤ i) ∧ (i < l.length)"),
    ("a // b", "a / b"),
    ('", ".join(ws)', '", ".intercalate ws'),
    ('s.split(",")', 's.splitOn ","'),
    ("s.upper()", "s.toUpper"),
])
def test_python_forms(spec, lean):
    assert lean_syntax.parse(lean_syntax.show(lspec_syntax.parse(spec))) == lean_syntax.parse(lean)


def test_comparison_inside_comparison_is_not_a_chain():
    assert to_lspec("(a = b) = c") == "(a == b) == c"
    assert lean_syntax.parse(round_trip("(a < b) = c")) == lean_syntax.parse("(a < b) = c")


@pytest.mark.parametrize("spec", ["[x for (a, b) in l]", "l[::2]", "range(0, n, k)"])
def test_unsupported_python_forms_say_so(spec):
    with pytest.raises(lean_syntax.Unsupported):
        lspec_syntax.parse(spec)


@pytest.mark.parametrize("spec, lean", [
    # several `for` nest as in Python (gpt-4.1, HumanEval he_000/he_040, 2026-12-26: rejected 13 times before)
    ("[(x, y) for x in a if x > 0 for y in b]",
     "(a.filter (fun x => x > 0)).flatMap (fun x => b.map (fun y => (x, y)))"),
    ("any(l[i] + l[j] == 0 for j in range(len(l)) for i in range(j))",
     "(List.range l.length).any (fun j => (List.range j).any (fun i => (l[i]! + l[j]!) = 0))"),
    ("all(l[i] <= l[j] for i in range(n) for j in range(i))",
     "(List.range n).all (fun i => (List.range i).all (fun j => l[i]! ≤ l[j]!))"),
    ("sum(x * y for x in a for y in b)", "(a.flatMap (fun x => b.map (fun y => x * y))).sum"),
])
def test_nested_comprehensions(spec, lean):
    assert lean_syntax.show(lspec_syntax.parse(spec, scope=("a", "b", "l", "n"))) == lean


@pytest.mark.parametrize("spec, lean", [
    # a constant step (gpt-4.1, HumanEval he_038/he_118, 2026-12-27: refused as unsupported)
    ("range(0, len(l), 3)", "List.range' 0 ((l.length + 2) / 3) 3"),
    ("range(1, n, 1)", "List.range' 1 (n - 1)"),
    ("range(len(l) - 2, 0, -1)", "(List.range' 1 (l.length - 2)).reverse"),
    ("range(n - 1, -1, -1)", "(List.range ((n - 1) + 1)).reverse"),
    ("range(n, 0, -2)", "(List.range ((n + 1) / 2)).map (fun _k => n - (_k * 2))"),
])
def test_stepped_range(spec, lean):
    assert lean_syntax.show(lspec_syntax.parse(spec, scope=("l", "n"))) == lean


def test_a_variable_is_never_a_builtin():
    """A goal's input called `string` (or a loop variable called `sum`) is that variable."""
    assert steps.to_lean("len(string)", "x", ["string"]) == "string.length"
    assert steps.to_lean("string(l)", "x") == "String.mk l"
    back = steps.to_engine({"law": "loop", "state": [["sum", "int", "0"]], "invariant": "sum == 0", "guard": "False",
                            "variant": "0", "result": "sum"}, ["l"])
    assert back["invariant"] == "sum = 0" and back["result"] == "sum"


@pytest.mark.parametrize("lean, scope", [
    ("String.mk (string.toList.take 2)", ["string"]),     # `string(...)` would be the input
    ("∀ (l : List Int), l.length = list.length", ["list"]),  # `list[int]` would index the input
    ("decide (bool = true) ∧ len.length = 0", ["bool", "len"]),
])
def test_printing_avoids_names_that_are_variables(lean, scope):
    """Printed for a scope, the text reads back to the same tree in that scope (`he_014`, `verina_advanced_48`)."""
    shown = steps.to_lspec(lean, "x", scope)
    assert lean_syntax.parse(steps.to_lean(shown, "x", scope)) == lean_syntax.parse(lean), shown
    assert "`" not in shown                                 # a variable in scope needs no escape


@pytest.mark.parametrize("spec, lean", [
    ("if x > 0 then x else -x + 1", "if x > 0 then x else -x + 1"),            # Lean's `else` reaches right
    ("p and (if n > 0 then q else True)", "p ∧ (if n > 0 then q else true)"),
    ("if h := i < len(l) then l[i] else 0", "if h : i < l.length then l[i]! else 0"),
])
def test_lean_style_conditional(spec, lean):
    assert lean_syntax.parse(steps.to_lean(spec, "x", ["x", "p", "n", "q", "i", "l"])) == lean_syntax.parse(lean)


def test_max_and_min_of_a_list_round_trip():
    lean = steps.to_lean("max(l[:3]) + min(l)", "x", ["l"])
    assert lean_syntax.parse(lean) == lean_syntax.parse("(l.take 3).max?.get! + l.min?.get!")
    assert steps.to_lspec(lean, "x", ["l"]) == "max(l[:3]) + min(l)"
    assert lean_syntax.parse(steps.to_lean("max(a, b)", "x", ["a", "b"])) == lean_syntax.parse("max a b")


def test_a_reused_name_shadows_the_goal_variable():
    """A loop's state named like an input is a new variable inside the loop; its initial value is the input."""
    back = steps.to_engine({"law": "loop", "state": [["found", "bool", "found"]], "invariant": "found == True",
                            "guard": "False", "variant": "0", "result": "found"}, ["l", "found"])
    assert back["state"] == [["found2", "Bool"]] and back["init"] == ["found"]
    assert back["result"] == "found2" and "found2" in back["invariant"]
    bind = steps.to_engine({"law": "bind", "var": "lo", "type": "int", "value": "lo + 1"}, ["lo"])
    assert bind["var"] == "lo2" and lean_syntax.parse(bind["prop"]) == lean_syntax.parse("lo2 = (lo + 1)")


@pytest.mark.parametrize("message, table, expected", [
    ("Unsupported: trailing '?'", feedback.SYNTAX_HINTS, "a if c else b"),
    ("failed to synthesize instance of type class HAdd str str ?m.3", feedback.TYPE_HINTS, "++"),
    ("Type mismatch x has type list rat but is expected to have type prop", feedback.TYPE_HINTS, "\"value\""),
    ("failed to synthesize instance of type class GetElem? (list int) int ?m.1", feedback.TYPE_HINTS, "to_nat"),
    ("unknown identifier `foo`", feedback.TYPE_HINTS, None),
])
def test_hints_name_the_usual_fix(message, table, expected):
    found = feedback.hints(message, table)
    assert (expected in found) if expected else found == ""


@pytest.mark.parametrize("spec, lean", [
    ("s.split(' ').filter(lambda g: g !== '')", "(s.splitOn \" \").filter (fun g => g != \"\")"),
    ("','.join(ws)", "\",\".intercalate ws"),
    ("x == 'o|' or c == 'o'", "x = \"o|\" ∨ c = 'o'"),                     # one character is a char
    ("p and (if n > 1 then q)", "p ∧ (n > 1 → q)"),                        # if without else: a statement
    ("p implies q", "p → q"),
])
def test_more_python_spellings(spec, lean):
    assert lean_syntax.parse(steps.to_lean(spec, "x", ["s", "ws", "x", "c", "p", "n", "q"])) == lean_syntax.parse(lean)


def test_missing_field_names_the_law_fields():
    with pytest.raises(steps.StepError, match="`expr`"):
        steps.to_engine({"law": "term", "var": "x", "type": "int", "prop": "x == 1"})
    assert "`string` is a value here" in feedback.hints("Function expected at\n  string\nbut this term", feedback.TYPE_HINTS)


def test_a_library_function_of_another_language_gets_its_l_spec_spelling_and_only_that_hint():
    take = feedback.hints("Function expected at take but this term has type ?m.1", feedback.TYPE_HINTS)
    assert "`l[:k]`" in take and "not defined at this step" not in take and take.count("Hint:") == 1
    assert "sorted(l, lambda a, b:" in feedback.hints("Unknown constant `List.sortBy`", feedback.TYPE_HINTS)
    assert "sorted(l, lambda a, b:" in feedback.hints("Invalid field `sortBy`: The environment", feedback.TYPE_HINTS)
    other = feedback.hints("Function expected at mergeSorted but this term has type ?m.5", feedback.TYPE_HINTS)
    assert "not defined at this step" in other and "not an L_spec function" not in other


@pytest.mark.parametrize("spec, lean", [
    ("forall j: nat, j < i ==> l[j] >= 0", "∀ (j : Nat), j < i → l[j]! ≥ 0"),       # Lean's typed binder
    ("exists k: int, k * k == n", "∃ (k : Int), k * k = n"),
    ("(lambda x: x + 1, 2)", "(fun x => x + 1, 2)"),                              # a lambda in a tuple is not
    ("¬ (a ≤ b) ∧ (p → q) ∨ a ≠ b", "¬ (a ≤ b) ∧ (p → q) ∨ a ≠ b"),               # Lean's symbols
])
def test_lean_binders_and_symbols(spec, lean):
    assert lean_syntax.parse(steps.to_lean(spec, "x", ["i", "l", "n", "a", "b", "p", "q"])) == lean_syntax.parse(lean)


@pytest.mark.parametrize("message, table, expected", [
    ("Unsupported: trailing '='", feedback.SYNTAX_HINTS, "`==`"),
    ("failed to synthesize instance of type class GetElem? str nat ?m.5", feedback.TYPE_HINTS, "list(s)[i]"),
    ("Unknown identifier `result.length`", feedback.TYPE_HINTS, "`result` is not defined"),
    ("Lean's error: type expected, got (list : Type ?u.5 → Type ?u.5)", feedback.TYPE_HINTS, "`list[int]`"),
    ('Type mismatch "0" has type str but is expected to have type nat', feedback.TYPE_HINTS, "without quotes, `0`"),
])
def test_more_hints(message, table, expected):
    assert expected in feedback.hints(message, table)


# --- conversions the translator inserts (repair.py) ------------------------------------------------------------------

def _repaired(step, error):
    from FormalLLM.dsl import repair
    return [({k: v for k, v in new.items() if new.get(k) != step.get(k)}, why) for new, why in repair.repairs(step, error)]


def test_repair_closing_brace_typo_only_when_unambiguous():
    from FormalLLM.dsl import repair
    he_070 = {"law": "term",
              "expr": "range(len(lst)).map(lambda k: s[k / 2] if k % 2 == 0 else s[len(lst) - 1 - k / 2]}"}
    with pytest.raises(steps.StepError):
        steps.to_engine(he_070, ["lst", "s"])
    fixed, why = repair.text_repairs(he_070)
    assert fixed["expr"].endswith("k / 2])") and "`}` read as `)`" in why
    steps.to_engine(fixed, ["lst", "s"])                                   # now it reads
    assert repair.text_repairs({"law": "term", "expr": "f({1: 2}"}) is None          # a `{` exists: not a typo
    assert repair.text_repairs({"law": "term", "expr": "f(x}}"}) is None             # counts do not match
    loop = {"law": "loop", "state": [["i", "nat", "len(l}"]], "invariant": "True"}
    assert repair.text_repairs(loop)[0]["state"][0][2] == "len(l)"


def test_a_cut_off_reply_is_told_so():
    from FormalLLM.dsl import prompts
    with pytest.raises(steps.StepError, match="cut off"):
        prompts.parse_reply('{"law": "loop", "state": [["i", "nat", "0"], ["m", "')      # probe v6, he_020
    with pytest.raises(steps.StepError, match="no JSON object found"):
        prompts.parse_reply("I think the loop should count down.")
    assert prompts.parse_reply('{"law": "term", "expr": "\\"}\\""}')["expr"] == '"}"'  # a brace in a string


def test_repair_bind_value_read_as_equation():
    step = {"law": "bind", "var": "j_next", "type": "Nat", "prop": "if found = true then j + 1 else l.length"}
    found = _repaired(step, "Type mismatch\n  if found = true then j + 1 else l.length\nhas type\n  ℕ : Type\n"
                            "but is expected to have type\n  Prop : Type")
    assert lean_syntax.parse(found[0][0]["prop"]) == lean_syntax.parse("j_next = (if found = true then j + 1 else l.length)")
    # a prop that mentions the variable is a statement about it: never read as its value (`lo = lo` says nothing)
    assert _repaired({"law": "bind", "var": "lo", "type": "Rat", "prop": "lo"},
                     "Type mismatch\n  lo\nhas type\n  ℚ\nbut is expected to have type\n  Prop") == []


@pytest.mark.parametrize("expr, error, expected", [
    ("List.drop 1 s.toList ++ List.take 1 s.toList",
     "Type mismatch\n  List.drop 1 s.toList ++ List.take 1 s.toList\nhas type\n  List Char : Type\nbut is expected to have "
     "type\n  String : Type", "String.mk (List.drop 1 s.toList ++ List.take 1 s.toList)"),
    ("if p then strings[i]! else []",
     "Application type mismatch: The argument\n  []\nhas type\n  List ?m.52 : Type ?u\nbut is expected to have type\n"
     "  String : Type\nin the application", 'if p then strings[i]! else ""'),
    ("List.foldl (fun acc c => acc + (c ∈ ['a', 'e'])) 0 s.toList",
     "failed to synthesize instance of type class\n  HAdd ℕ Prop ?m.118",
     "List.foldl (fun acc c => acc + (if c ∈ ['a', 'e'] then 1 else 0)) 0 s.toList"),
    ("(lst[i]!).toNat + 1", "Invalid field `toNat`: The environment does not contain `Nat.toNat`, so it is not "
     "possible to project the field `toNat` from an expression\n  lst[i]!\nof type `ℕ`", "lst[i]! + 1"),
])
def test_repair_conversions(expr, error, expected):
    found = _repaired({"law": "term", "expr": expr}, error)
    assert lean_syntax.parse(found[0][0]["expr"]) == lean_syntax.parse(expected)


def test_repair_char_one_occurrence_offered():
    step = {"law": "term", "expr": "(s.splitOn 'o').length + s.toList.count 'o'"}
    found = _repaired(step, "Type mismatch\n  'o'\nhas type\n  Char\nbut is expected to have type\n  String")
    shown = [f["expr"] for f, _ in found]
    assert len(shown) == 3                                  # both, the first only, the second only
    assert lean_syntax.parse(shown[1]) == lean_syntax.parse("(s.splitOn \"o\").length + s.toList.count 'o'")


def test_repair_needs_a_rejection():
    from FormalLLM.dsl import repair
    assert repair.repairs({"law": "term", "expr": "s ++ t"}, "unknown identifier `t`") == []


@pytest.mark.parametrize("spec, lean", [
    ("l.sorted()", "l.mergeSort"),                         # a function written as a method
    ("l.len()", "l.length"),
    ("l.indexOf(x)", "l.idxOf x"),                         # another language's spelling
])
def test_method_spellings(spec, lean):
    assert lean_syntax.parse(steps.to_lean(spec, "x", ["l", "x"])) == lean_syntax.parse(lean)


def test_text_repairs_juxtaposed_call():
    """Lean's `x.m a` and `f (x)` read as calls (gpt-5.4-mini on Verina); keywords before `(` are kept."""
    from FormalLLM.dsl import repair
    fixed, why = repair.text_repairs({"law": "term", "expr": "l.find?(lambda x: x > 0).getD 0"})
    assert fixed["expr"] == "l.find?(lambda x: x > 0).getD(0)" and "f(x)" in why
    assert repair.text_repairs({"law": "term", "expr": "o.getD nums[0]"})[0]["expr"] == "o.getD(nums[0])"
    assert repair.text_repairs({"law": "term", "expr": "decide (x)"})[0]["expr"] == "decide(x)"
    for kept in ("a and (b or c)", "not (x in l)", "exists (m: nat): m < n"):
        assert repair.text_repairs({"law": "term", "expr": kept}) is None


def test_text_repairs_lambda_params_and_trailing_arg():
    from FormalLLM.dsl import repair
    fixed, why = repair.text_repairs({"law": "term", "expr": "incs.foldl(lambda a b: if b > a then b else a) 0"})
    assert fixed["expr"] == "incs.foldl(lambda a, b: if b > a then b else a, 0)"
    assert repair.text_repairs({"law": "term", "expr": "xs.foldl(lambda a, x: a + x, 0)"}) is None


def test_text_repairs_lean_quantifiers_and_method_space():
    from FormalLLM.dsl import repair
    assert repair._fix_text("forall j < i, f(j)")[0] == "forall j < i: f(j)"
    assert repair._fix_text("forall x: int, x > 0")[0] == "forall (x: int): x > 0"
    assert repair._fix_text("(nums.find? (lambda x: x > 0)).getD 0")[0] == "(nums.find?(lambda x: x > 0)).getD(0)"
    assert repair._fix_text("l.foldl(lambda acc x => acc + x) 0")[0] == "l.foldl(lambda acc, x: acc + x, 0)"


def test_text_repairs_single_equals():
    from FormalLLM.dsl import repair
    assert repair._fix_text("cnt > 0 ==> cnt = len(l)")[0] == "cnt > 0 ==> cnt == len(l)"
    assert repair._fix_text("(ps = [] ==> r == 1)")[0] == "(ps == [] ==> r == 1)"
    for kept in ("let p: nat = 3; p == 3", "a <= b and b >= c and a != c and (p <==> q)", "x == 1"):
        assert repair._single_eq(kept) is None


def test_typed_quantifiers_in_lean_spelling():
    from FormalLLM.dsl import steps
    scope = [("xs", "List Nat"), ("res", "List (Nat × Nat)")]
    assert steps.to_lean("forall (p: nat), p in xs ==> p > 0", "statement", scope) == "∀ (p : Nat), (p ∈ xs) → (p > 0)"
    assert steps.to_lean("forall (pair: tuple[nat,nat]) in res: pair.1 > 0", "statement", scope) == "∀ pair ∈ res, pair.1 > 0"
    assert steps.to_lean("forall (i: nat), (j: nat): i + j >= 0", "statement", scope) == "∀ (i : Nat) (j : Nat), (i + j) ≥ 0"


def test_text_repairs_as_nat():
    from FormalLLM.dsl import repair
    assert repair._fix_text("m as nat")[0] == "to_nat(m)"
    assert repair._fix_text("(n - p) as nat")[0] == "to_nat((n - p))"


def test_text_repairs_let_in():
    from FormalLLM.dsl import repair
    from FormalLLM.dsl.lspec_syntax import parse
    fixed, why = repair._fix_text("let p = acc.foldl(lambda a, q: a * q.1, 1) in p * rem == n and i <= len(l)")
    assert why and fixed.startswith("let p = acc.foldl(lambda a, q: a * q.1, 1) ; p * rem")
    parse(fixed, ("acc", "rem", "n", "i", "l"))
    assert repair._fix_text("let b = x in l; b")[1] == []          # membership in the value
    assert repair._fix_text("all(x in l for x in m)")[1] == []


def test_text_repairs_some_and_spaced_binders():
    from FormalLLM.dsl import repair
    assert repair._fix_text("dup == some x")[0] == "dup == some(x)"
    assert repair._fix_text("some(x)")[1] == [] and repair._fix_text("something x")[1] == []
    assert repair._fix_text("exists j k: j < k")[0] == "exists j, k: j < k"
    assert repair._fix_text("forall x in l: x > 0")[1] == []
    # the comma repair leaves L_spec's own name list alone
    assert repair._fix_text("exists j, k: j < k")[1] == []
    assert repair._fix_text("forall x, x > 0")[0] == "forall x: x > 0"


def test_let_in_nested_and_typed_let_rec_params():
    from FormalLLM.dsl import repair, steps, feedback
    fixed = repair._fix_text("let rec subs(xs) := match xs with | [] => [[]] | x :: t => let r = subs(t) in r ++ r "
                             "in subs(l)")[0]
    assert fixed == "let rec subs(xs) := match xs with | [] => [[]] | x :: t => let r = subs(t) ; r ++ r ; subs(l)"
    assert repair._fix_text("let a = 1 in let b = 2 in a + b")[0] == "let a = 1 ; let b = 2 ; a + b"
    lean = steps.to_lean("let rec inc(l: list[int]): bool = match l with | [] => True | x :: t => inc(t); inc(l)",
                         "expr", ("l",))
    assert lean.startswith("let rec inc (l : List Int) : Bool :=")
    assert "let rec" in feedback.hints("This pattern contains metavariables: []", feedback.TYPE_HINTS)


def test_bounded_binder_keeps_tuple_pattern():
    from FormalLLM.dsl import steps
    assert steps.to_lean("forall (x: nat) in l: x > 0", "invariant", ("l",)) == "∀ x ∈ l, x > 0"


def test_text_repairs_bounded_comma_and_semicolon_in():
    from FormalLLM.dsl import repair
    assert repair._fix_text("forall x in f(a, b), x > 0")[0] == "forall x in f(a, b): x > 0"
    assert repair._fix_text("forall x in l: f(x, y)")[1] == []
    assert repair._fix_text("let a = 1; in a + 1")[0] == "let a = 1; a + 1"
    assert repair._fix_text("forall j < len(acc) - 1 ==> acc[j] != 0")[0] == "forall j < len(acc) - 1: acc[j] != 0"
    assert repair._fix_text("forall j: j < n ==> p(j)")[1] == []


def test_text_repairs_bare_cast_and_bang_index():
    from FormalLLM.dsl import repair, steps
    fixed = repair._fix_text("(i + 1, if a[i] === t then (if r == -1 then i as int else r) else r)")[0]
    assert fixed == "(i + 1, if a[i] === t then (if r == -1 then (i as int) else r) else r)"
    assert steps.to_lean(fixed, "expr", ("a", "t", "i", "r")).startswith("(i + 1, if")
    assert repair._fix_text("(x as int) + 1")[1] == []
    assert repair._fix_text("a[i] as rat / 2")[0] == "(a[i] as rat) / 2"
    assert repair._fix_text("forall i: i < n ==> a[i]! <= a[i + 1]!")[0] == "forall i: i < n ==> a[i] <= a[i + 1]"
    assert repair._fix_text("a[i] != b[i]")[1] == []
    assert repair._fix_text("(Nat.sqrt n * Nat.sqrt n) === n")[0] == "(Nat.sqrt(n) * Nat.sqrt(n)) === n"
    assert repair._fix_text("x.f a ==> p")[0] == "x.f(a) ==> p"


def test_method_space_keeps_tuple_argument():
    from FormalLLM.dsl import repair, steps
    assert repair._fix_text("o.getD (0, 0).2")[0] == "o.getD((0, 0)).2"
    assert repair._fix_text("if a then o.getD 0 else 0")[0] == "if a then o.getD(0) else 0"
    assert steps.to_lean("let rec f (x: nat): nat = x; f(1)", "expr", ()).startswith("let rec f (x : Nat) : Nat :=")


def test_let_rec_local_application_and_typed_eq():
    from FormalLLM.dsl import repair
    fixed = repair._fix_text("let rec f (xs : list[int]) : nat = match xs with | [] => 0 | x :: t => 1 + f t; f l")[0]
    assert fixed == "let rec f(xs : list[int]) : nat = match xs with | [] => 0 | x :: t => 1 + f(t); f(l)"
    assert repair._fix_text("let rec g(x) = x; g y and z")[0] == "let rec g(x) = x; g(y) and z"


def test_curried_let_rec_and_lambda_comma():
    from FormalLLM.dsl import repair, steps
    text = "let rec cnt (m : nat) (e : nat) := if m % p == 0 then cnt (m / p) (e + 1) else (m, e); cnt n 0"
    fixed = repair._fix_text(text)[0]
    assert fixed.endswith("cnt(m / p, e + 1) else (m, e); cnt(n, 0)")
    assert steps.to_lean(fixed, "expr", ("p", "n")).startswith("let rec cnt (m : Nat) (e : Nat) :=")
    assert repair._fix_text("lambda prod p, prod * p")[0] == "lambda prod, p: prod * p"
    import pytest
    with pytest.raises(Exception, match="numbered from 1"):
        steps.to_lean("pair.0", "expr", ("pair",))


def test_text_repairs_missing_close():
    from FormalLLM.dsl import repair
    assert repair._fix_text("(l.map(lambda x: x + 1).foldl(lambda a, b: a + b, 0)")[0] == \
        "(l.map(lambda x: x + 1).foldl(lambda a, b: a + b, 0))"
    assert repair._missing_close("f(a))") is None


def test_bounded_binder_patterns_are_lean():
    from FormalLLM.dsl import steps
    # Lean takes `∀ x ∈ l` with a plain name only (checked in Lean): a one-name pattern is the name, a tuple is matched
    assert steps.to_lean("forall (pair) in acc: pair.1 > 0", "invariant", ("acc",)) == "∀ pair ∈ acc, pair.1 > 0"
    assert steps.to_lean("forall (p, e) in acc: p > 0", "invariant", ("acc",)) == \
        "∀ _x0 ∈ acc, match _x0 with | (p, e) => p > 0"


def test_typed_names_with_lean_comma():
    from FormalLLM.dsl import steps, repair
    fixed = repair._fix_text("forall a b: nat, a < b ==> p[a] <= p[b]")[0]
    assert steps.to_lean(fixed, "invariant", ("p",)) == "∀ (a : Nat) (b : Nat), (a < b) → (p[a]! ≤ p[b]!)"


def test_len_variable_and_paren_argument():
    from FormalLLM.dsl import repair
    assert repair._fix_text("xs.map(lambda len: len + 1)")[0] == "xs.map(lambda `len`: `len` + 1)"
    assert repair._fix_text("len(xs) + 1")[1] == []
    assert repair._fix_text("xs.foldl (lambda acc, x: acc + x) (xs[0])")[0] == "xs.foldl(lambda acc, x: acc + x, xs[0])"
    assert repair._missing_close("len((a.filter(f) == 0") is None


def test_python_only_escapes_become_lean_hex_escapes():
    # verina_advanced_67: '\0' is Python, not Lean ("invalid escape sequence")
    assert lean_syntax.show(lspec_syntax.parse("'\0'")) == "'\x00'"
    assert lean_syntax.show(lspec_syntax.parse("'\n'")) == "'\n'"
    assert lean_syntax.show(lspec_syntax.parse('"a\0b\t"')) == '"a\x00b\t"'


def test_sorted_pairs_are_lexicographic_like_python():
    # verina_advanced_76: Mathlib's `≤` on a product is componentwise, so plain mergeSort did not sort the pairs
    lex = "(fun a b => (toLex a) ≤ (toLex b))"
    assert lean_syntax.show(lspec_syntax.parse("sorted(l.map(lambda x: (-x, x)))")) == \
        f"(l.map (fun x => (-x, x))).mergeSort {lex}"
    assert lean_syntax.show(lspec_syntax.parse("sorted(zip(a, b))")) == f"(zip a b).mergeSort {lex}"
    assert lean_syntax.show(lspec_syntax.parse("sorted(l)")) == "l.mergeSort"
    assert lean_syntax.show(lspec_syntax.parse("sorted(l.map(lambda x: (x, x, x)))")) == \
        "(l.map (fun x => (x, x, x))).mergeSort"


def test_exists_puts_its_nat_bound_first_so_lean_decides_it():
    # verina_advanced_78: `∃ j, i < j ∧ j < n ∧ p` has no Decidable instance; `∃ j, j < n ∧ ...` has
    assert lean_syntax.show(lspec_syntax.parse("exists j: i < j and j < len(l) and l[j] == 0")) == \
        "∃ j, (j < l.length) ∧ ((i < j) ∧ (l[j]! = 0))"
    assert lean_syntax.show(lspec_syntax.parse("exists j: j < n and i < j")) == "∃ j, (j < n) ∧ (i < j)"
    assert lean_syntax.show(lspec_syntax.parse("exists x: int, a < x and x < b")) == "∃ (x : Int), (a < x) ∧ (x < b)"


def test_a_string_slice_is_a_string_like_python():
    # verina_advanced_67: Lean's `String.take` is a `String.Slice`; `s[:i]` of a `str` is the string of its characters
    scope = ["s", "i", "l", "acc"]
    assert steps.to_lean("s[:i]", "x", scope, ["s"]) == "String.mk (s.toList.take i)"
    assert steps.to_lean("s[i:]", "x", scope, ["s"]) == "String.mk (s.toList.drop i)"
    assert steps.to_lean("s[::-1]", "x", scope, ["s"]) == "String.mk s.toList.reverse"
    assert steps.to_lean("l[:i]", "x", scope, ["s"]) == "l.take i"                 # a list is sliced as before
    assert steps.to_lean("s[:i]", "x", scope) == "s.take i"                        # type unknown: as before
    lean = steps.to_lean("decodeRLE(acc) == s[:i]", "x", scope, ["s"])
    assert steps.to_lean(steps.to_lspec(lean, "x", scope), "x", scope, ["s"]) == lean
    # a loop's state of type `str` is a string where it is in scope; one of another type shadows a string input
    loop = steps.to_engine({"law": "loop", "state": [["t", "str", '""'], ["s", "list[nat]", "[]"]],
                            "invariant": "t[:0] == \"\" and s[:1] == []", "guard": "False", "variant": "0",
                            "result": "t"}, ["s"], ["s"])
    assert "String.mk (t.toList.take 0)" in loop["invariant"] and "String.mk (s" not in loop["invariant"]


def test_implicit_and_instance_binders_after_a_typed_one():
    # verina_advanced_71's lemma: the comma after `{α: Type}` does not end the binders (regression from 7395be9)
    text = "forall {α: Type}, {β: Type}, [LinearOrder(β)], (f: α ==> β), (b: α): f(b) <= f(b)"
    lean = lean_syntax.show(lspec_syntax.parse(text))
    assert lean.startswith("∀ {α : Type} {β : Type} [LinearOrder β] (f : α → β) (b : α),"), lean
    assert lean_syntax.show(lspec_syntax.parse("forall (p: nat), p >= 0")) == "∀ (p : Nat), p ≥ 0"


def test_bounded_forall_in_parentheses_is_decidable():
    """he_025 (GPT-5.4, 2026-12-22): the translator's `∀ k, ((2 ≤ k) ∧ (k < d)) → ...` must become the decidable
    `∀ k, k < d → ...` form, or the falsifier's command fails and a false step reads as unproved"""
    from FormalLLM.lean import smallscope
    assert smallscope._decidable_form("(∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ (k ∣ m)))") == "(∀ k, k < d → (2 ≤ k) → (¬ (k ∣ m)))"
    assert smallscope._decidable_form("(∀ k, ((k < (d + 1)) ∧ (2 ≤ k)) → P k)") == "(∀ k, k < (d + 1) → (2 ≤ k) → P k)"
    assert smallscope._decidable_form("∀ k, 2 ≤ k ∧ k < d → ¬ k ∣ m") == "∀ k, k < d → 2 ≤ k → ¬ k ∣ m"


def test_square_root_hint_and_refusal():
    """he_071 (GPT-5.4, 2026-12-22): `sqrt` is unknown, and Mathlib's `Rat.sqrt` is not the square root"""
    from FormalLLM.lean import lspec_agent
    shown = feedback.hints("Function expected at sqrt but this term has type ?m.1", feedback.TYPE_HINTS)
    assert "isqrt(n)" in shown and "is not defined at this step" not in shown
    assert lspec_agent.FOREIGN_SQRT.search('{"law": "term", "expr": "Rat.sqrt(x)"}')
    assert not lspec_agent.FOREIGN_SQRT.search('{"law": "term", "expr": "isqrt(floor_nat(x * 40000))"}')


def test_parenthesised_cast_is_computed_then_converted():
    """he_071 (2026-12-22): `((e) as rat)` is `(↑(e) : Rat)`, e in its own type; `(a - b as int)` stays Lean's cast"""
    from FormalLLM.dsl import lspec_syntax, lean_syntax
    tree = lspec_syntax.parse("(((m + 1) / 2) as rat) / 100", ["m"])
    assert lean_syntax.show(tree) == "((↑((m + 1) / 2) : Rat)) / 100"
    assert lspec_syntax.show(tree) == "(((m + 1) / 2) as rat) / 100"
    assert lean_syntax.show(lspec_syntax.parse("(a - b as int)", ["a", "b"])) == "(a - b : Int)"


def test_wide_falsifier_reaches_trial_division():
    """he_025 (2026-12-22): naturals up to 12 when the small values find nothing"""
    from FormalLLM.lean import smallscope
    b = "(n : Nat) (d : Nat) (m : Nat) (h : d * d ≤ m) (h2 : d ∣ m)"
    wide = smallscope.falsifier(b, "m / d < 3", wide=True)
    assert wide and "12]" in wide and "12]" not in smallscope.falsifier(b, "m / d < 3")
    assert smallscope.falsifier("(s : String)", "s.length < 9", wide=True) is None


def test_efficient_algorithms_names_hint_and_refusal():
    """2026-12-24: the library's polynomial algorithms read and print as L_spec; a specification over every subsequence
    shows the hint; a program that lists every subsequence is refused, an invariant that mentions it is not"""
    from FormalLLM.dsl import prompts
    from FormalLLM.lean import engine, lspec_agent
    for lean, spec in [("Refine.lisLength nums", "lis_length(nums)"), ("Refine.maxProduct nums", "max_product(nums)"),
                       ("((Refine.lcs a.toList b.toList).length : Int)", "(len(lcs(list(a), list(b))) as int)")]:
        assert lspec_syntax.show(lean_syntax.parse(lean)) == spec
        assert lean_syntax.show(lspec_syntax.parse(spec, ["a", "b", "nums"])) == lean
    verina = ("def f_postcond (nums : List Int) (result: Nat) : Prop :=\n  let allSubseq := (nums.foldl fun acc x => "
              "acc ++ acc.map (fun sub => x :: sub)) [[]] |>.map List.reverse\n  True")
    assert prompts.efficient_hint(verina) and prompts.efficient_hint("def g := l.sublists")
    assert not prompts.efficient_hint("def g (l : List Int) : Prop := l.length > 0")
    assert lspec_agent.EXPONENTIAL.search("(nums.foldl (fun acc x => acc ++ List.map (fun sub => x :: sub) acc) [[]])")
    assert lspec_agent.EXPONENTIAL.search("(nums.foldl (fun acc x => acc ++ acc.map (fun sub => x :: sub)) [[]])")
    assert lspec_agent.EXPONENTIAL.search("nums.sublists.filter (· ≠ [])")
    assert not lspec_agent.EXPONENTIAL.search("Refine.lisLength nums")
    assert not lspec_agent.EXPONENTIAL.search("acc ++ [x :: sub]")
    assert engine.lean_args("p a (Refine.lcs a.toList (b.toList)) h", len("p a (Refine.lcs"), 2) == ["a.toList", "(b.toList)"]
    tac = engine.efficient_tactics("f_postcond nums (Refine.lisLength nums) h_precond", "f_postcond", "f_precond", verina)
    assert len(tac) == 1 and "Refine.lisLength_spec nums" in tac[0]


def test_search_specifications_hint_and_tactics():
    """2026-12-25: a specification that searches every number up to the input (trial division, 10^n numbers, every
    walk) shows the library's efficient functions, and the prover closes the goal for a program that uses them"""
    from FormalLLM.dsl import prompts
    from FormalLLM.lean import engine
    trial = "def p_postcond (n : Nat) (result: Bool) :=\n  result = true ↔ (n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0)"
    assert "Nat.minFac" in " ".join(prompts.efficient_hint(trial))
    assert "Refine.powMod" in " ".join(prompts.efficient_hint("def m_postcond (n p r : Nat) := r = 2 ^ n % p"))
    assert not prompts.efficient_hint("def g (l : List Int) : Prop := l.length > 0")
    tac = engine.number_tactics("p_postcond n (decide (Nat.Prime n)) h_precond", "p_postcond", "p_precond", trial)
    assert tac and "Refine.prime_iff_trial" in tac[-1]
    assert "Refine.div_minFac_largest n" in engine.number_tactics("d_postcond n (n / Nat.minFac n) h_precond",
                                                                   "d_postcond", "d_precond", "")[0]
    assert "Refine.powMod_eq" in engine.number_tactics("m_postcond n p (Refine.powMod 2 n p) h_precond",
                                                        "m_postcond", "m_precond", "")[0]
    assert not engine.number_tactics("q_postcond n (n + 1) h_precond", "q_postcond", "q_precond", trial)
    count = ("def s_postcond (n : Nat) (result: Nat) :=\n  result = ((List.range (10 ^ n)).filter (fun m => "
             "10 ^ (n - 1) ≤ m ∧ (m / 10 ^ (n - 1) = 1 ∨ m % 10 = 1))).length")
    tac = engine.closed_form_tactics("s_postcond n (if n = 1 then 1 else 18 * 10 ^ (n - 2)) h_precond", "s_postcond",
                                     "s_precond", count)
    assert len(tac) == 1 and "Refine.starts_ends_one n" in tac[0]


def test_value_search_refused_on_search_specifications():
    """2026-12-25: on a specification stated by a search up to an input number, a program that decides that search
    (or loops a yes/no answer up to the input) is refused; efficient programs and output-building loops are not"""
    from types import SimpleNamespace
    from FormalLLM.lean import lspec_agent
    task = SimpleNamespace(params=[("n", "Nat")], prelude=(
        "def p_postcond (n : Nat) (result: Bool) :=\n  result = true ↔ (n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0)\n"
        "def primeSpec (n : Nat) : Prop := n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0"))
    goal = SimpleNamespace(ctx=None)
    refused = [{"law": "term", "expr": "decide (n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0)"},
               {"law": "term", "expr": "(List.range (n + 1)).any (fun m => n = 4 ^ m)"},
               {"law": "cases", "cond": "primeSpec n"},
               {"law": "loop", "state": [["i", "Nat"], ["f", "Bool"]], "init": ["0", "false"], "invariant": "True",
                "guard": "i < n", "variant": "n - i", "result": "f"}]
    allowed = [{"law": "term", "expr": "decide (Nat.Prime n)"}, {"law": "term", "expr": "n / Nat.minFac n"},
               {"law": "term", "expr": "(List.range (Nat.log 4 n + 1)).any (fun m => n = 4 ^ m)"},
               {"law": "loop", "state": [["i", "Nat"], ["acc", "List Nat"]], "init": ["0", "[]"], "invariant": "True",
                "guard": "i < n", "variant": "n - i", "result": "acc"}]
    for step in refused:
        assert lspec_agent.value_search(step, goal, task), step
    for step in allowed:
        assert not lspec_agent.value_search(step, goal, task), step
    bound = SimpleNamespace(ctx=[("n", "Nat"), ("m", "Nat")], hyps=[("h1", "m = n")])
    assert lspec_agent.value_search({"law": "term", "expr": "decide (∃ k, k < m + 2 ∧ k ^ 3 = m)"}, bound, task)
    assert not lspec_agent.value_search({"law": "term", "expr": "decide (∃ k, k < m + 2 ∧ k ^ 3 = m)"},
                                        SimpleNamespace(ctx=[("m", "Nat")], hyps=[("h1", "m = Nat.sqrt n")]), task)
    plain = SimpleNamespace(params=[("n", "Nat")], prelude="def s_postcond (n : Nat) (result: Nat) := 2 * result = n * (n + 1)")
    assert not lspec_agent.value_search(refused[3], goal, plain)


@pytest.mark.parametrize("spec, lean", [
    # Python orders tuples lexicographically (gpt-4.1, HumanEval 158, 2026-12-27)
    ("(f(a), a) < (f(b), b)", "((f a) < (f b)) ∨ (((f a) = (f b)) ∧ (a < b))"),
    ("(a, b) >= (c, d)", "(c < a) ∨ ((c = a) ∧ (d ≤ b))"),
    ("(a, b) == (c, d)", "(a, b) = (c, d)"),
])
def test_tuple_order(spec, lean):
    assert lean_syntax.show(lspec_syntax.parse(spec, scope=("a", "b", "c", "d", "f"))) == lean


def test_repairs_of_python_habits():
    from FormalLLM.dsl import repair
    step = {"law": "term", "expr": "if l.length > 0 then l.max?.get! else none"}
    error = ("Application type mismatch: The argument none has type Option ?m.24 but is expected to have type Int in "
             "the application if l.length > 0 then l.max?.get! else none")
    assert any(new["expr"] == "if l.length > 0 then some l.max?.get! else none" for new, _ in repair.repairs(step, error))
    loop = {"law": "loop", "state": [["i", "Int"]], "init": ["l.length - 1"], "invariant": "i < l.length ∧ l[i]! > 0",
            "guard": "i ≥ 0", "variant": "i + 1", "result": "i"}
    error = "failed to synthesize instance of type class GetElem? (List Int) Int ?m.42 ?m.43"
    assert any(new["invariant"] == "(i < l.length) ∧ (l[Int.toNat i]! > 0)" for new, _ in repair.repairs(loop, error))
    error = "Type mismatch i + 1 has type Int but is expected to have type Nat"
    assert any(new["variant"] == "Int.toNat (i + 1)" for new, _ in repair.repairs(loop, error))
    # the state's indices converted already, a bound variable left: every index (he_135, 2026-12-29)
    loop = {"law": "loop", "state": [["r", "Int"]], "init": ["-1"], "guard": "False", "variant": "0", "result": "r",
            "invariant": "∀ j, r < j → l[j - 1]! ≤ l[j]!"}
    error = "failed to synthesize instance of type class GetElem? (List Int) Int ?m.42 ?m.43"
    assert any(new["invariant"] == "∀ j, (r < j) → (l[Int.toNat (j - 1)]! ≤ l[Int.toNat j]!)"
               for new, _ in repair.repairs(loop, error))


def test_comma_before_for():
    """`any(p(x), for x in l)`: a stray comma, read as the generator (gpt-4.1, he_132, 2026-12-29)."""
    assert lean_syntax.show(lspec_syntax.parse("any(x > 0, for x in l)", scope=("l",))) == "l.any (fun x => x > 0)"


@pytest.mark.parametrize("spec, message", [
    ("(len(l.filter(lambda c: c == 0), len(l)))", "`len` takes one argument"),   # a misplaced parenthesis (he_155)
    ("all(k < n ==> l[k] > 0)", "of a condition, not of a list"),                   # a missing generator (he_132)
    ("any(not (n == 0))", "of a condition, not of a list"),
])
def test_slips_are_named(spec, message):
    with pytest.raises(Exception, match=re.escape(message)):
        lspec_syntax.parse(spec, scope=("l", "n", "k"))
    assert lean_syntax.show(lspec_syntax.parse("all(l)", scope=("l",))) == "l.all (fun _b => _b)"


@pytest.mark.parametrize("spec, lean", [
    ("forall k: k < n: p(k)", "∀ k, (k < n) → (p k)"),          # the condition, then the statement (he_001)
    ("exists k: k < n: p(k)", "∃ k, (k < n) ∧ (p k)"),
    ("(x : int)", "(x : Int)"),                                    # still an ascription
])
def test_condition_then_statement(spec, lean):
    assert lean_syntax.show(lspec_syntax.parse(spec, scope=("n", "p", "x"))) == lean

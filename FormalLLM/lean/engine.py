"""The Lean refinement engine: apply a law to a goal, have Lean judge its obligations, and certify a finished derivation.

    task = LeanTask.from_dir(...)
    with LeanSession() as lean:
        derivation = Derivation(task, lean)
        step = derivation.apply(derivation.root.goal.id, Loop(...))          # Lean checks the obligations
        if not step.ok:
            print(step.feedback())                                            # what Lean could not prove, and why
        ...
        certificate = derivation.certify()                                   # compile the whole term, #print axioms, run tests

Three layers of defence, the same idea as the earlier Z3 + Coq pair but with one prover: (1) each law's obligations are
proved on their own, so a wrong step is rejected where it is made; (2) the finished tree is one Lean term of type
``{ ρ : T // post }`` whose elaboration re-checks every obligation in context; (3) ``#print axioms`` must not list
``sorryAx``, and the program is run on the task's tests.
"""
import hashlib
import json
import os
import re
import time
from collections import defaultdict
from contextlib import contextmanager
import dataclasses
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from FormalLLM.lean.laws import (Goal, HOLE, IllFormed, Law, Obligation, Rendered, RESULT, law_from_json, with_bound)


def _binder_names(binders: str) -> Optional[List[str]]:
    """The names bound by ``(a : A) (h : P a) ...``; ``None`` if there are implicit or instance binders."""
    names, depth, start = [], 0, None
    for k, ch in enumerate(binders):
        if ch in "{[" and depth == 0:
            return None
        if ch == "(":
            if depth == 0:
                start = k + 1
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and start is not None:
                names += binders[start:k].split(":", 1)[0].split()
    return names
from FormalLLM.lean import cache, smallscope
from FormalLLM.lean.lemmas import EVAL_SET, LEMMAS, SIMP_SET
from FormalLLM.lean.session import LeanSession
from FormalLLM.lean.task import LeanTask

#: rewrites to the forms the shape tactics are written for, tried first inside those tactics only (never in the shared simp
#: sets, so a proof that works on the written form is never disturbed): ``max(l)`` written as ``l.max?.get!``, the first of a
#: filter as ``(l.filter p)[0]!``, a search as a fold with ``||`` (gpt-5.4-mini on Verina, 2026-11-13)
NORMALIZE = ("(try simp only [Refine.ite_filter_getElem_eq_find, Refine.ite_filter_ne_nil_eq_find] at *); "
             "(try simp only [Refine.foldl_ite_gt_map, Refine.foldl_ite_gt_eq_max, Refine.foldl_ite_ge_eq_max, Refine.max_get_eq_foldl_int,Refine.max_get_eq_foldl_nat, Refine.min_get_eq_foldl_int, "
             "Refine.min_get_eq_foldl_nat, Refine.filter_getElem_zero_eq_find, Refine.filter_head_eq_find, "
             "Refine.foldl_or_eq_any, Refine.foldl_and_eq_all, Refine.foldl_decide_or_eq_any, Bool.false_or, "
             "Bool.true_and, Nat.add_sub_cancel_left] at *); ")
#: the same, with the maximum of a list of naturals folded from 0 (``foldl max 0``, the form brute-force specs state)
NORMALIZE_ZERO = NORMALIZE.replace("Refine.max_get_eq_foldl_nat", "Refine.max_get_eq_foldl_zero_nat")

#: the library ``lib_chain`` chains over, as ``solve_by_elim`` arguments: the lemmas up to the task-family facts added from
#: 28 Oct (``filter_mergeSort_key`` on). With those (many hypotheses each) the search no longer fails fast but runs out of
#: heartbeats (he_009, he_010, he_022 regressed); ``lib_apply`` and the portfolio still use the whole library
_NAMES = __import__("FormalLLM.lean.lemmas", fromlist=["NAMES"]).NAMES
LIBRARY = ", ".join(f"Refine.{n}" for n in _NAMES[:_NAMES.index("filter_mergeSort_key")])
#: lemmas ``grind`` refuses ("failed to find an usable pattern": an iff over a binder, a conclusion with no subterm to match).
#: One refused argument fails the whole ``grind [...]`` call, so ``lib_grind`` failed on every goal while they were listed.
#: It is not in the cascade: everything certified so far was certified without it, and running it on every goal that the
#: cascade fails made the runs several times slower and spent the heartbeats certificates need (he_010)
NO_GRIND_PATTERN = {
    "forall_mem_iff_idx", "exists_mem_iff_idx", "exists_le_succ", "forall_le_succ", "forall_mem_toList_iff_idx",
    "exists_mem_toList_iff_idx", "forall_mem_array_iff_idx", "exists_mem_array_iff_idx", "forall_mem_drop_iff",
    "exists_mem_drop_iff", "forall_mem_take_iff", "filter_pair_le", "ts_inner_init", "ts_outer_init", "ts_inner_step",
    "ts_inner_exit", "ts_outer_step", "ts_lex_all", "ts_pairwise_none", "mergeSort_key_le", "mergeSort_key_le_nat",
    "pairwise_mergeSort_key_le", "filter_mergeSort_key", "filter_mergeSort_key_int", "filter_mergeSort_key_nat",
    "filter_ne_append_filter_eq_perm", "pow_iff_of_factor", "mod_left_of_common_divisors", "mod_right_of_common_divisors",
    "le_of_common_divisors", "mergeSort_key_then_le", "mergeSort_key_then_not_lt", "mergeSort_key_then_le_prop",
    "mergeSort_key_then_not_lt_prop",
    "foldl_pair_count", "foldl_pair_count_fst", "foldl_pair_count_snd"}
#: ... the rest, as ``grind`` arguments
LIBRARY_GRIND = ", ".join(f"Refine.{n}" for n in __import__("FormalLLM.lean.lemmas", fromlist=["NAMES"]).NAMES
                          if n not in NO_GRIND_PATTERN)
#: ``(apply L; all_goals first | assumption | (simp_all; done) | omega | decide) | ...`` for every library lemma (fails fast
#: on a mismatch; ``decide`` for side goals about the task's constant lists, he_148's ``solarPlanets.length ≤ 8``, under a
#: budget: a ``decide`` that runs out of heartbeats is not caught by ``first`` and would end the whole cascade)
LIBRARY_APPLY = "".join(f"(apply Refine.{n}; all_goals first | assumption | (simp_all; done) | omega | lib_budget 5 decide) | "
                        for n in __import__("FormalLLM.lean.lemmas", fromlist=["NAMES"]).NAMES)
#: ... and side goals for ``grind`` too; a side goal over members (``∀ g ∈ l, P g``) whose facts the simp set turned into
#: the index form (``∀ k < l.length, P l[k]``) is bridged by naming the member's index (he_001)
LIBRARY_APPLY_GRIND = "".join(
    f"(apply Refine.{n}; all_goals first | assumption | (simp_all; done) | omega | grind | "
    f"(intro _ hmem; obtain ⟨_, _, rfl⟩ := List.getElem_of_mem hmem; grind)) | "
    for n in __import__("FormalLLM.lean.lemmas", fromlist=["NAMES"]).NAMES)


#: the longest run with a property found by brute force over (start, length) pairs (Verina advanced_30): the maximum
#: is attained by a run that cannot be extended on either side, and no window one longer has the property
STREAK_TACTIC = 'unfold {post}\n  generalize hR : List.foldl max 0 _ = R\n  obtain ⟨hA, hB⟩ := Refine.foldl_max_filter_flat _ _ _ _ hR\n  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range] at hA hB\n  have hlen : R ≤ {l}.length := by\n    rcases hA with h0 | ⟨s, hs, hRm, hle, _⟩ <;> omega\n  refine ⟨?_, ?_, ?_⟩\n  · intro hnil; subst hnil; simp at hlen; omega\n  · intro hpos\n    rcases hA with h0 | ⟨s, hs, hRm, hle, hinc⟩\n    · omega\n    · simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, List.all_eq_true]\n      refine ⟨s, by omega, hle, ?_, ?_, ?_⟩\n      · intro i hi; exact hinc i (by omega) (by omega)\n      · by_contra hc\n        simp only [not_or, not_le] at hc\n        obtain ⟨hs0, hlt⟩ := hc\n        have := hB (s - 1) (by omega) (R + 1) (by omega) ⟨by omega, fun i hi hi1 => by\n          rcases i with _ | i\n          · have e : s - 1 + 0 + 1 = s := by omega\n            simp only [e, Nat.add_zero]; exact hlt\n          · rw [show s - 1 + (i + 1) + 1 = s + i + 1 by omega, show s - 1 + (i + 1) = s + i by omega]\n            exact hinc i (by omega) (by omega)⟩\n        omega\n      · by_contra hc\n        simp only [not_or, not_le] at hc\n        obtain ⟨hne, hlt⟩ := hc\n        have := hB s (by omega) (R + 1) (by omega) ⟨by omega, fun i hi hi1 => by\n          by_cases hiR : i + 1 < R\n          · exact hinc i (by omega) hiR\n          · rw [show s + i + 1 = s + R by omega, show s + i = s + R - 1 by omega]; exact hlt⟩\n        omega\n  · simp only [List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]\n    intro st hst\n    by_contra hc\n    push_neg at hc\n    have hb : st + (R + 1) ≤ {l}.length := by\n      rcases Nat.eq_zero_or_pos R with h | h\n      · omega\n      · have := (hc (R - 1) (by omega)).1; omega\n    have := hB st (by omega) (R + 1) (by omega) ⟨hb, fun i hi hi1 => (hc i (by omega)).2⟩\n    omega'
#: a run-length encoding loop exit (Verina advanced_67): the decoded prefix is the whole string, counts are positive and
#: neighbouring characters differ (the invariant's chain, reversed)
RLE_EXIT_TACTIC = 'unfold {post}\n  obtain ⟨hi, hdec, hpos, hchain⟩ := {hi}\n  have hlen : {i} = {s}.toList.length := by omega\n  rw [hlen, List.take_of_length_le (le_refl _)] at hdec\n  refine ⟨fun p hp => hpos p (List.mem_reverse.mp hp), ?_, ?_⟩\n  · have hc : List.IsChain (fun a b : Char × Nat => a.1 ≠ b.1) {acc}.reverse := by\n      rw [List.isChain_reverse]; exact hchain.imp (fun a b h => Ne.symm h)\n    intro k hk\n    rw [List.isChain_iff_getElem] at hc\n    have := hc k (by omega)\n    rw [getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) (by omega)]; exact this\n  · rw [hdec]; first | rfl | (apply String.ext; simp [Refine.string_toList_mk])'

#: next greater element (Verina advanced_57): each result is the program's own match on findIdx? and find?, the
#: discriminants rewritten by simp (cases/generalize cannot: the match is not type correct when abstracted)
NEXT_GREATER_TACTIC = 'unfold {post}; unfold {pre} at h_precond\n  obtain ⟨_, _, hall⟩ := h_precond\n  simp only [List.all_eq_true, decide_eq_true_eq] at hall\n  refine ⟨by simp, ?_, ?_⟩\n  · simp only [List.all_eq_true, List.mem_range]; intro i hi\n    have hv : {a}[i] ∈ {b} := hall _ (List.getElem_mem hi)\n    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,\n      Option.getD_some, gt_iff_lt]\n    generalize hval : {a}[i] = val at hv ⊢\n    cases hj : {b}.findIdx? (fun x => x == val) with\n    | none =>\n      exfalso; rw [List.findIdx?_eq_none_iff] at hj; have := hj val hv; simp at this\n    | some idx =>\n      (try dsimp only)\n      rcases Option.eq_none_or_eq_some (List.find? (fun x => decide (val < {b}[idx + x + 1]?.getD 0)) (List.range ({b}.length - idx - 1))) with hn | ⟨off, hn⟩ <;> simp [hn]\n  · simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]\n    rintro _ ⟨val, hval, rfl⟩\n    split\n    · simp\n    · rename_i idx _\n      split\n      · simp\n      · rename_i off hoff\n        right\n        have hm := List.mem_of_find?_eq_some hoff\n        rw [List.mem_range] at hm\n        rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _'

#: TASK-SPECIFIC (Verina advanced_58, the n-th ugly number): the task's own divideOut/isUgly evaluated on powers
#: of two, which are all ugly and below 2 ^ (n - 1); the only tactic here that names a task's helper functions
UGLY_EXIT_TACTIC = 'have divideOut_one : ∀ (p : Nat), divideOut 1 p = 1 := by\n    intro p\n    unfold divideOut; split\n    · rename_i h; exfalso; have := h.2.2; have := h.1; rw [Nat.one_mod_eq_zero_iff] at *; omega\n    · rfl\n  have divideOut_pow2 : ∀ (k : Nat), divideOut (2 ^ k) 2 = 1 := by\n    intro k\n    induction k with\n    | zero => exact divideOut_one 2\n    | succ k ih =>\n      unfold divideOut\n      rw [dif_pos ⟨by norm_num, by positivity, by rw [Nat.pow_succ]; simp⟩]\n      have e : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]\n      simp only [e]; exact ih\n  have isUgly_pow2 : ∀ (k : Nat), isUgly (2 ^ k) = true := by\n    intro k\n    unfold isUgly\n    rw [if_neg (by positivity)]\n    simp only [divideOut_pow2, divideOut_one]; rfl\n  have ugly_count_ge : ∀ (m : Nat), m ≤ ((List.range (2 ^ m)).filter (fun i => isUgly i)).length := by\n    intro m\n    have hsub : ((List.range m).map (fun k => 2 ^ k)) ⊆ (List.range (2 ^ m)).filter (fun i => isUgly i) := by\n      intro x hx\n      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx\n      rw [List.mem_range] at hk\n      rw [List.mem_filter, List.mem_range]\n      exact ⟨Nat.pow_lt_pow_right (by norm_num) hk, isUgly_pow2 k⟩\n    have hnd : ((List.range m).map (fun k => 2 ^ k)).Nodup :=\n      (List.nodup_range).map (fun a b h => Nat.pow_right_injective (le_refl 2) h)\n    have := (List.subperm_of_subset hnd hsub).length_le\n    simpa using this\n  unfold {post}; unfold {pre} at h_precond\n  obtain ⟨hx, hc, hlt⟩ := h1i\n  by_cases hg : x < 2 ^ (n - 1)\n  · have h2 : isUgly x = true ∧ c + 1 = n := by\n      by_contra hne; exact h1g ⟨hg, hne⟩\n    exact ⟨h2.1, by omega⟩\n  · have hxe : x = 2 ^ (n - 1) := by omega\n    have hge := ugly_count_ge (n - 1)\n    rw [← hxe] at hge\n    exact ⟨hxe ▸ isUgly_pow2 (n - 1), by omega⟩'

#: TASK-SPECIFIC (Verina advanced_67, run-length encoding): the loop step, with the task's ``decodeRLE`` facts proved
#: in place (append, single pair, reversed cons)
RLE_STEP_TACTIC = "have str_mk_append : ∀ (a b : List Char), String.mk (a ++ b) = String.mk a ++ String.mk b := by\n    intro a b\n    apply String.ext\n    rw [String.toList_append]\n    simp only [Refine.string_toList_mk]\n  have dec_append : ∀ (xs ys : List (Char × Nat)), decodeRLE (xs ++ ys) = decodeRLE xs ++ decodeRLE ys := by\n    intro xs ys\n    induction xs with\n    | nil => simp [decodeRLE]\n    | cons p t ih =>\n      obtain ⟨c, n⟩ := p\n      simp only [List.cons_append, decodeRLE, ih]\n      rw [String.append_assoc]\n  have dec_single : ∀ (c : Char) (n : Nat), decodeRLE [(c, n)] = String.mk (List.replicate n c) := by\n    intro c n\n    simp [decodeRLE]\n  have dec_rev_cons : ∀ (c : Char) (n : Nat) (rest : List (Char × Nat)), decodeRLE ((c, n) :: rest).reverse = decodeRLE rest.reverse ++ String.mk (List.replicate n c) := by\n    intro c n rest\n    rw [List.reverse_cons, dec_append, dec_single]\n  have rle_step2 : ∀ (cs : List Char) (i : Nat) (acc : List (Char × Nat)), i < cs.length → (i ≤ cs.length ∧ decodeRLE acc.reverse = String.mk (cs.take i) ∧ (∀ p ∈ acc, 0 < p.2) ∧ List.IsChain (fun a b => a.1 ≠ b.1) acc) → (i + 1 ≤ cs.length ∧ decodeRLE (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc).reverse = String.mk (cs.take (i + 1)) ∧ (∀ p ∈ (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc), 0 < p.2) ∧ List.IsChain (fun a b => a.1 ≠ b.1) (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc)) := by\n    intro cs i acc hi hinv\n    obtain ⟨_, hdec, hpos, hch⟩ := hinv\n    have htake : String.mk (cs.take (i + 1)) = String.mk (cs.take i) ++ String.mk [cs[i]!] := by\n      rw [Refine.take_succ_bang cs i hi, str_mk_append]\n    refine ⟨by omega, ?_⟩\n    rw [htake, ← hdec]\n    generalize cs[i]! = c\n    cases acc with\n    | nil =>\n      simp [decodeRLE]\n    | cons p rest =>\n      obtain ⟨c', n⟩ := p\n      split_ifs with h\n      · have hc : c' = c := by simpa using h\n        subst hc\n        simp only [List.headD_cons, List.tail_cons]\n        refine ⟨?_, ?_, ?_⟩\n        · rw [dec_rev_cons, dec_rev_cons, List.replicate_succ', str_mk_append, String.append_assoc]\n        · intro q hq\n          rcases List.mem_cons.mp hq with rfl | hq'\n          · simp\n          · exact hpos q (List.mem_cons_of_mem _ hq')\n        · cases rest with\n          | nil => simp\n          | cons r rs =>\n            rw [List.isChain_cons_cons] at hch ⊢\n            exact hch\n      · have hc : c' ≠ c := fun e => h (by simp [e])\n        refine ⟨?_, ?_, ?_⟩\n        · rw [dec_rev_cons, dec_rev_cons]; simp [List.replicate]\n        · intro q hq\n          rcases List.mem_cons.mp hq with rfl | hq'\n          · simp\n          · exact hpos q hq'\n        · rw [List.isChain_cons_cons]\n          exact ⟨fun e => hc e.symm, hch⟩\n  (try dsimp only); exact ⟨rle_step2 _ _ _ ‹_› ‹_›, by omega⟩"

def _balanced(text: str, start: int) -> int:
    """Index just past the parenthesis group opening at ``text[start] == "("``."""
    depth = 0
    for k in range(start, len(text)):
        depth += {"(": 1, ")": -1}.get(text[k], 0)
        if depth == 0:
            return k + 1
    return len(text)

#: the library's efficient algorithms (lemmas.py, 2026-12-24) and their specifications: (number of list arguments, the
#: specification instantiated). A program calling one is proved through it: the postcondition's "every subsequence"
#: becomes ``List.Sublist`` (``mem_allsub_iff`` and its forms), and the specification gives the witness and the bound
EFFICIENT_SPECS = {
    "Refine.lisLength": (1, "Refine.lisLength_spec {0}"),
    "Refine.lcs": (2, "Refine.lcs_spec {0} {1}"),
    "Refine.maxProduct": (1, "Refine.maxProduct_spec {0} (by first | assumption | (simp_all; done) | (intro _h; simp_all))"),
}
EFFICIENT_SIMP = ("List.contains_iff_mem, List.elem_iff, List.all_eq_true, List.any_eq_true, List.mem_map, List.mem_filter, "
                  "Refine.mem_allsub_iff, Refine.mem_allsub_arr_iff, Refine.exists_mem_allsub_iff, "
                  "Refine.exists_mem_allsub_arr_iff, List.mem_sublists, decide_eq_true_eq, Refine.string_toList_mk, "
                  "Refine.string_length_mk, ne_eq, Refine.foldl_mul_eq, one_mul")
#: a specification's own enumeration of subsequences and its own "strictly increasing" (Verina advanced_24 writes both as
#: local recursive functions): their meaning, proved by induction in place, so the same tactic applies
LOCAL_SUBSEQ = re.compile(r"let rec (\w+) \(([\w']+) : List (\w+)\) : List \(List \3\) :=\s*match \2 with\s*\| \[\] => \[\[\]\]\s*"
                          r"\| ([\w']+) :: ([\w']+) =>\s*let ([\w']+) := \1 \5\s*\6 \+\+ \6\.map \(fun ([\w']+) => \4 :: \7\)")
LOCAL_INCREASING = re.compile(r"let rec (\w+) \(([\w']+) : List (\w+)\) : Bool :=\s*match \2 with\s*\| \[\] \| \[_\] => true\s*"
                              r"\| ([\w']+) :: ([\w']+) :: ([\w']+) => \4 < \5 && \1 \(\5 :: \6\)")


def lean_args(text: str, start: int, count: int) -> Optional[List[str]]:
    """The ``count`` arguments of the application whose function ends at ``text[start]``: a parenthesised group or a
    token (``a.toList``); ``None`` if there are fewer."""
    out, k = [], start
    while len(out) < count:
        while k < len(text) and text[k] == " ":
            k += 1
        if k >= len(text) or text[k] in ")],⟩":
            return None
        if text[k] == "(":
            end = _balanced(text, k)
            out.append(text[k:end])
            k = end
        else:
            m = re.match(r"[^\s()\[\],⟨⟩]+", text[k:])
            if not m:
                return None
            out.append(m.group(0))
            k += m.end()
    return out


#: a specification that counts the n-digit numbers starting or ending with 1 by listing all 10^n numbers (HumanEval
#: he_083): ``Refine.starts_ends_one`` gives the closed form, 1 or 18·10^(n-2) (2026-12-25)
STARTS_ENDS_ONE = re.compile(r"\(List\.range \(10 \^ (\w+)\)\)\.filter \(fun (\w+) => 10 \^ \(\1 - 1\) ≤ \2 ∧ "
                             r"\(\2 / 10 \^ \(\1 - 1\) = 1 ∨ \2 % 10 = 1\)\)")
#: the specification's own walks on a grid (HumanEval he_129: ``walksOf``, ``gridCells``, ``stepsFrom``): every walk
#: of k cells, 4^k of them; ``Refine.lexMinWalk`` is the greedy walk, proved the least by ``Refine.lexMinWalk_spec``
GRID_WALKS = re.compile(r"def (\w+) \(n : Nat\) : Nat → List \(List \(Nat × Nat\)\)\s*\| 0 => \[\[\]\]\s*"
                        r"\| 1 => \((\w+) n\)\.map \(fun c => \[c\]\)\s*"
                        r"\| k \+ 2 => \(\1 n \(k \+ 1\)\)\.flatMap \(fun w => \((\w+) n w\.getLast!\)\.map")


def closed_form_tactics(statement: str, post: str, pre: str, prelude: str) -> List[str]:
    """Close a goal whose specification enumerates, for a program that computes the same value efficiently: the count
    of the n-digit numbers starting or ending with 1 as a closed form, the least grid walk as the greedy walk."""
    tactics = []
    if not statement.startswith(post):
        return tactics
    m = STARTS_ENDS_ONE.search(prelude or "")
    if m:
        tactics.append(f"(try unfold {pre} at *)\n  have _hc := Refine.starts_ends_one {m.group(1)} (by omega)\n"
                       f"  simp only [{post}]\n  first | omega | (split at _hc <;> simp_all <;> omega) | (simp_all; done)")
    g = GRID_WALKS.search(prelude or "")
    if g and "Refine.lexMinWalk" in statement:
        walks, cells, steps = g.group(1), g.group(2), g.group(3)
        tactics.append(
            f"(try unfold {pre} at *)\n"
            f"  have _hw : ∀ n k, {walks} n k = Refine.walks ({cells} n) ({steps} n) k := by\n"
            "    intro n k\n    induction k with\n    | zero => rfl\n    | succ k ih =>\n      cases k with\n"
            f"      | zero => rfl\n      | succ k => simp only [{walks}, Refine.walks, ih]\n"
            f"  have _hs : ∀ n, 2 ≤ n → ∀ c ∈ {cells} n, {steps} n c ≠ [] ∧ ∀ q ∈ {steps} n c, q ∈ {cells} n := by\n"
            "    intro n hn c hc\n    refine ⟨?_, fun q hq => (List.mem_filter.mp hq).1⟩\n    obtain ⟨i, j⟩ := c\n"
            f"    simp only [{cells}, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hc\n"
            "    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hc\n    rcases Nat.lt_or_ge (b + 1) n with h | h\n"
            "    · exact List.ne_nil_of_mem (a := (a, b + 1))\n"
            f"        (List.mem_filter.mpr ⟨by simp [{cells}]; omega, by simp⟩)\n"
            "    · exact List.ne_nil_of_mem (a := (a, b - 1))\n"
            f"        (List.mem_filter.mpr ⟨by simp [{cells}]; omega, by simp; omega⟩)\n"
            f"  have _hc : ∀ n, 1 ≤ n → {cells} n ≠ [] := by\n"
            f"    intro n hn\n    exact List.ne_nil_of_mem (a := (0, 0)) (by simp [{cells}]; omega)\n"
            f"  unfold {post}\n  simp only [_hw]\n  casesm* _ ∧ _\n"
            "  exact Refine.lexMinWalk_spec _ _ _ (_hc _ (by omega)) (_hs _ (by omega)) _ (by omega)")
    return tactics


def number_tactics(statement: str, post: str, pre: str, prelude: str, binders: str = "") -> List[str]:
    """Close a number-theory specification stated by trial division up to ``n`` (HumanEval, Verina) for a program
    that computes it in about √n or log n steps: ``decide (Nat.Prime n)`` and ``Nat.minFac`` (divisors up to √n),
    ``Nat.primeFactorsList``, ``Refine.powMod`` (repeated squaring), and closed forms divided by a constant
    (2026-12-25)."""
    start = f"(try unfold {post} {pre} at *)\n  (try casesm* _ ∧ _)\n  "
    tactics = []
    if "Nat.Prime" in statement and not statement.startswith(post):
        # a bind's property of the primality test (``(fun p => p = true ↔ primeSpec n) (decide (Nat.Prime n))``)
        tactics.append(start + "(try beta_reduce)\n  (try simp only [primeSpec] at *)\n"
                       "  simp only [decide_eq_true_eq, Refine.prime_iff_trial] at *")
    if not statement.startswith(post):
        return tactics
    if "Nat.Prime" in binders and "Nat.Prime" not in statement:
        # a case on the primality test (``h1 : Nat.Prime n``) against a specification stated by trial division (he_150)
        tactics.append(start + "(try simp only [primeSpec] at *)\n  simp only [Refine.prime_iff_trial] at *\n  (try simp_all)")
    if "Nat.log 2" in statement and "natAbs" in statement and "∃" in statement:
        # an exponent searched up to a logarithmic bound written another way (he_076: log₂ (|x| + 1) + 2)
        tactics.append(f"(try unfold {post} {pre} at *)\n  by_cases _hx : x = 1\n  · simp [_hx]\n"
                       "  · simp only [_hx, if_false, decide_eq_true_eq, false_or, Bool.false_or]\n"
                       "    rw [← Refine.pow_search_int_le]\n"
                       "    all_goals first | omega | (left; exact _hx) | (have := Nat.log_mono_right (b := 2) "
                       "(show x.natAbs ≤ x.natAbs + 1 by omega); omega) | (have := Refine.log2_le_self (x.natAbs + 1); omega)")
    e = re.search(r"∃ \w+ ?: ?Nat, (\w+) ?= ?(\d+) ?\^ ?\w+", prelude or "")
    if e and "Nat.log" in statement and ".any" in statement:
        # "n is a power of b" by a search below a logarithmic bound (verina_advanced_14: `Nat.log 2 n + 1`, base 4)
        tactics.append(start + f"rw [Refine.exists_pow_iff_range {e.group(2)} {e.group(1)} _ (by norm_num)]\n"
                       "  first | omega | exact Nat.lt_succ_self _ | "
                       "exact Nat.lt_succ_of_le (Nat.log_anti_left (by norm_num) (by norm_num))")
    if re.search(r"Nat\.log 2 \(?\w+\.natAbs\)? \+ 3", statement):   # an exponent searched up to log₂ |x| + 2 (he_076)
        tactics.append(start + "rw [Refine.pow_search_int]\n  simp [List.any_eq_true]")
    if "Nat.sqrt" in statement and "^ 3" in statement:       # a cube root searched up to √m + 1 (he_077)
        tactics.append(start + "first | exact (Refine.cube_search _).symm | exact Refine.cube_search _ | "
                       "(simp only [← Refine.cube_search] at *; done)")
    m = re.search(r"Nat\.log 2 \(?(\w+)\.toNat", statement)
    if m and re.search(r"def pow \(base : Int\) \(exp : Nat\) : Int", prelude or ""):
        # an exponent of 2 searched up to log₂ n, with the specification's own `pow` (verina_advanced_23)
        tactics.append(f"(try unfold {pre} at *)\n"
                       "  have _hp : ∀ x : Nat, _root_.pow 2 x = (2 : Int) ^ x := by\n    intro x\n    induction x with\n"
                       "    | zero => simp [_root_.pow]\n    | succ k ih => simp [_root_.pow, ih, pow_succ]; ring\n"
                       f"  have _hs := Refine.pow2_search {m.group(1)} (_root_.pow 2) _hp\n  unfold {post}\n"
                       "  split_ifs with hb\n  · exact _hs.mpr hb\n  · intro hex; exact hb (_hs.mp hex)")
    if "Nat.Prime" in statement:
        if "List.range' 2" in (prelude or ""):
            m = re.search(r"decide \(Nat\.Prime (\w+)\)", statement)
            if m:
                tactics.append(start + f"simp only [decide_eq_true_eq]\n  rw [Refine.prime_iff_range'_all {m.group(1)} (by omega)]\n"
                               "  refine ⟨id, fun h => ?_⟩\n"
                               "  simpa [List.all_eq_true, List.any_eq_true, and_assoc] using h")
        tactics.append(start + "(try simp only [primeSpec] at *)\n  simp only [decide_eq_true_eq, Refine.prime_iff_trial] at *\n"
                       "  (try simp_all)")
    m = re.search(r"\(?(\w+) / (?:Nat\.minFac \1|\1\.minFac)\b", statement)
    if m:
        tactics.append(start + f"exact Refine.div_minFac_largest {m.group(1)} (by omega)")
    m = re.search(r"\(?(?:Nat\.primeFactorsList (\w+)|(\w+)\.primeFactorsList)\)?\.foldl max 0", statement)
    if m:
        x = m.group(1) or m.group(2)
        tactics.append(start + f"obtain ⟨_h1, _h2, _h3⟩ := Refine.maxPrimeFactor_spec {x} (by omega)\n"
                       "  first | exact ⟨_h1, _h2, fun q _ hq hd => _h3 q hq hd⟩ | exact ⟨_h1, _h2, _h3⟩ | grind")
    m = re.search(r"\(?Nat\.primeFactorsList (\w+)\)?\[\(?\(?Nat\.primeFactorsList \1\)?\.length - 1\)?\]!", statement)
    if m:                                                    # the last prime factor (he_059, GPT-5.4 mini)
        tactics.append(start + f"rw [Refine.lastPrimeFactor_eq {m.group(1)} (by omega)]\n"
                       f"  obtain ⟨_h1, _h2, _h3⟩ := Refine.maxPrimeFactor_spec {m.group(1)} (by omega)\n"
                       "  first | exact ⟨_h1, _h2, fun q _ hq hd => _h3 q hq hd⟩ | exact ⟨_h1, _h2, _h3⟩ | grind")
    if "primeFactorsList" in statement and "length = 3" in statement:
        tactics.append(start + "simp only [decide_eq_true_eq] at *\n"
                       "  first | exact (Refine.three_primes_iff _).symm | exact Refine.three_primes_iff _ | "
                       "(simp only [Refine.three_primes_iff] at *; done)")
    if "Refine.powMod" in statement:
        tactics.append(start + "simp only [Refine.powMod_eq] at *\n  first | rfl | (simp_all; done) | omega")
    if re.search(r"\) / \d+\)? h_precond$|\) / \d+\)$", statement):
        tactics.append(start + "first | exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd | (simp; done) | "
                       "(rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd]) | "
                       "exact Nat.mul_div_cancel' (Refine.sum_odd_fourth_dvd _)")
    return tactics


def efficient_tactics(statement: str, post: str, pre: str, prelude: str) -> List[str]:
    """Close "the result is the best over every subsequence" for a program that calls the library's algorithm."""
    tactics = []
    for name, (count, spec) in EFFICIENT_SPECS.items():
        for m in re.finditer(re.escape(name) + r"(?![\w'])", statement):
            args = lean_args(statement, m.end(), count)
            if not args:
                continue
            local = []
            simp = EFFICIENT_SIMP
            sub = LOCAL_SUBSEQ.search(prelude or "")
            if sub:
                f, x, r = f"{post}.{sub.group(1)}", sub.group(4), sub.group(7)
                local.append(
                    f"have _hsub : ∀ (xs l : List {sub.group(3)}), l ∈ {f} xs ↔ l.Sublist xs := by\n"
                    f"    intro xs\n    induction xs with\n    | nil => intro l; simp [{f}]\n    | cons x xs ih =>\n"
                    f"      intro l\n      simp only [{f}, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]\n"
                    f"      constructor\n      · rintro (h | ⟨r, hr, rfl⟩)\n        · exact Or.inl h\n"
                    f"        · exact Or.inr ⟨r, rfl, hr⟩\n      · rintro (h | ⟨r, rfl, hr⟩)\n        · exact Or.inl h\n"
                    f"        · exact Or.inr ⟨r, hr, rfl⟩\n  ")
                simp += ", _hsub"
            inc = LOCAL_INCREASING.search(prelude or "")
            if inc:
                g = f"{post}.{inc.group(1)}"
                local.append(
                    f"have _hinc : ∀ l : List {inc.group(3)}, {g} l = true ↔ l.Pairwise (· < ·) := by\n"
                    f"    intro l\n    induction l with\n    | nil => simp [{g}]\n    | cons x t ih =>\n      cases t with\n"
                    f"      | nil => simp [{g}]\n      | cons y r =>\n"
                    f"        rw [{g}, Bool.and_eq_true, ih, decide_eq_true_eq]\n        constructor\n"
                    f"        · rintro ⟨hxy, hp⟩\n          refine List.Pairwise.cons ?_ hp\n          intro z hz\n"
                    f"          rcases List.mem_cons.mp hz with rfl | hz\n          · exact hxy\n"
                    f"          · exact lt_trans hxy ((List.pairwise_cons.mp hp).1 z hz)\n        · intro hp\n"
                    f"          exact ⟨(List.pairwise_cons.mp hp).1 y (by simp), (List.pairwise_cons.mp hp).2⟩\n  ")
                simp += ", _hinc"
            tactics.append(f"(try unfold {pre} at *)\n  " + "".join(local) +
                           f"have _hs := {spec.format(*args)}\n  (try unfold {post})\n  (try dsimp only)\n"
                           f"  simp only [{simp}] at *\n"
                           "  first | grind | aesop | (simp_all; done) | omega | "
                           "(obtain ⟨⟨_w, _h1, _h2, _h3⟩, _h4⟩ := _hs; exact ⟨⟨_w, ⟨_h1, _h2⟩, by omega⟩, "
                           "fun _l ⟨_l1, _l2⟩ => by have := _h4 _l _l1 _l2; omega⟩)")
            break
    return tactics



def _atom_after(text: str, k: int) -> Tuple[str, int]:
    """The term starting at ``text[k]`` (after spaces): a parenthesised group, or a name with ``.field``/``[i]!`` parts."""
    while k < len(text) and text[k] == " ":
        k += 1
    if k < len(text) and text[k] == "(":
        end = _balanced(text, k)
    else:
        m = re.match(r"[\w.']+(?:\[[^\[\]]*\]!?)*", text[k:])
        end = k + (m.end() if m else 0)
    return text[k:end], end


def _atom_before(text: str, end: int) -> str:
    """The term ending just before ``text[end]``: a parenthesised group or a dotted name."""
    if end > 0 and text[end - 1] == ")":
        depth, k = 0, end - 1
        while k >= 0:
            depth += {")": 1, "(": -1}.get(text[k], 0)
            if depth == 0:
                return text[k:end]
            k -= 1
        return ""
    m = re.search(r"[\w.']+$", text[:end])
    return m.group(0) if m else ""


def _fold_extrema(statement: str) -> List[Tuple[str, str, str]]:
    """The ``(min|max, seed, list)`` of each ``List.foldl min|max SEED L`` or ``L.foldl min|max SEED`` in the statement."""
    found = []
    for m in re.finditer(r"List\.foldl (min|max) ", statement):
        seed, k = _atom_after(statement, m.end())
        lst, _ = _atom_after(statement, k)
        if seed and lst:
            found.append((m.group(1), seed, lst))
    for m in re.finditer(r"\.foldl (min|max) ", statement):
        if statement[max(0, m.start() - 4):m.start()] == "List":
            continue
        lst = _atom_before(statement, m.start())
        seed, _ = _atom_after(statement, m.end())
        if seed and lst:
            found.append((m.group(1), seed, lst))
    return list(dict.fromkeys(found))


def _mergesort_heads(statement: str) -> List[Tuple[str, str]]:
    """The ``(L, F)`` of each ``(L.mergeSort (F))[0]!`` in the statement: L an identifier or a parenthesised group."""
    found = []
    for m in re.finditer(r"\.mergeSort \(", statement):
        end = m.start()
        if end > 0 and statement[end - 1] == ")":
            depth, k = 0, end - 1
            while k >= 0:
                depth += {")": 1, "(": -1}.get(statement[k], 0)
                if depth == 0:
                    break
                k -= 1
            lst = statement[k:end]
        else:
            lst = re.search(r"[\w.']+$", statement[:end])
            lst = lst.group(0) if lst else ""
        close = _balanced(statement, m.end() - 1)
        cmp = statement[m.end():close - 1]
        if lst and statement[close:close + 5] == ")[0]!" and (lst, cmp) not in found:
            found.append((lst, cmp))
    return found


def _exit_guard(binders: str) -> Optional[Tuple[str, str, str]]:
    """A loop exit's negated guard of the form ``(hNg : ¬ ((A) ∧ (¬ (B))))``: ``(name, A, B)``, else None."""
    m = re.search(r"\((h\d+g) : ¬ \(", binders)
    if not m:
        return None
    inner_start = m.end() - 1
    inner = binders[inner_start + 1:_balanced(binders, inner_start) - 1].strip()
    if not inner.startswith("("):
        return None
    a_end = _balanced(inner, 0)
    rest = inner[a_end:].strip()
    if not rest.startswith("∧ (¬ (") or not rest.endswith("))"):
        return None
    return m.group(1), inner[1:a_end - 1], rest[len("∧ (¬ ("):-2]


def _nat_subtractions(text: str) -> List[Tuple[str, str]]:
    """Every ``(L) - (R)`` with both sides parenthesised, innermost first: ``[(L, R), ...]``."""
    out = []
    for m in re.finditer(r"\) - \(", text):
        k, depth = m.start(), 0                       # the group closing at ``text[k]``
        while k >= 0:
            depth += {")": 1, "(": -1}.get(text[k], 0)
            if depth == 0:
                break
            k -= 1
        right_start = m.end() - 1
        right_end = _balanced(text, right_start)
        if k >= 0:
            out.append((text[k + 1:m.start()], text[right_start + 1:right_end - 1]))
    return sorted(set(out), key=lambda p: len(p[0]) + len(p[1]))


def _binder_types(binders: str) -> List[Tuple[str, str]]:
    """``(a b : List Int) (s : String)`` -> ``[("a", "List Int"), ("b", "List Int"), ("s", "String")]``."""
    out, depth, start = [], 0, None
    for k, ch in enumerate(binders):
        if ch == "(":
            if depth == 0:
                start = k + 1
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and start is not None and ":" in binders[start:k]:
                names, typ = binders[start:k].split(":", 1)
                out += [(n, typ.strip()) for n in names.split() if not n.startswith("h")]
    return out


def _hypotheses(binders: str) -> List[Tuple[str, str]]:
    """Every top-level binder ``(name : type)``, hypotheses included: ``[("h1i", "(... ↔ ...)"), ...]``."""
    out, depth, start = [], 0, None
    for k, ch in enumerate(binders):
        if ch == "(":
            if depth == 0:
                start = k + 1
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and start is not None and " : " in binders[start:k]:
                name, typ = binders[start:k].split(" : ", 1)
                out.append((name.strip(), typ.strip()))
    return out


def make_cascade(extra_simp=(), task_defs=(), pre="True"):
    """The tactic that proves an obligation, and its *diagnosis* form (a part no tactic closes becomes ``sorry``, so that
    Lean reports its goal state). It reduces ``fun`` redexes and projections, splits conjunctions, then tries each tactic in
    turn. ``Refine.*`` are the lemmas of ``lemmas.py``; ``extra_simp`` are helper lemmas a step brought along."""
    simp = ", ".join([SIMP_SET, *extra_simp])
    # the task's own helper definitions (``fib4Spec``, ``isPal``...): unfold them one step and finish by arithmetic. Last, because
    # unfolding a recursive definition can hit Lean's recursion limit, which ``first`` cannot catch (he_046, he_063)
    defs = ", ".join(task_defs)
    defs_alt = (f" | (simp_all [{simp}, {defs}]; done) | (simp_all [{simp}, {defs}] <;> omega) | "
                f"(simp only [{defs}] at * <;> grind)") if task_defs else ""
    # helper lemmas are used three ways: as rewrite rules (above); by ``apply`` when the goal is one of their conclusions (the
    # hypotheses are then discharged by ``simp_all``); and by ``grind``, which instantiates them by pattern
    helpers = ""
    if extra_simp:
        names = ", ".join(extra_simp)
        # ``done``: ``simp_all`` succeeds without closing a goal, and ``first`` then takes this alternative: the proof ended
        # with "unsolved goals", which reads as an ill-formed step (he_012: five of o3-mini's loops refused that way)
        applied = " | ".join(f"(apply {n} <;> simp_all; done)" for n in extra_simp)
        helpers = f"{applied} | (grind [{names}]) | (simp_all [{simp}] <;> grind [{names}]) | "
    groups = _cascade_groups(simp, helpers, defs_alt, pre)
    tactic = ("(try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | "
              f"(simp_all [{simp}]; done) | (simp_all [{simp}]; omega) | (simp_all; omega) | "
              f"(simp_all [{simp}, Nat.mul_comm]; done) | (simp_all [{simp}, mul_assoc]; done) | "
              f"(split <;> simp_all [{simp}]; done) | "
              f"(split_ifs <;> simp_all [{simp}] <;> omega) | (simp_all [{simp}, Nat.mul_comm, Nat.mul_left_comm]; done) | "
              # a quantifier over members whose predicate mentions a loop variable (``∀ w ∈ words, f w ≤ f words[b]!``): turn it into
              # the index form the invariant uses, then let ``grind`` close it (``simp_all`` leaves it open: found on he_158)
              f"(rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | "
              + helpers +
              f"(norm_num; done) | (simp_all [{simp}]; norm_num; done) | "
              # a goal that is a library fact as stated (``he_034``'s was ``Refine.dedup_mergeSort_strict`` exactly): apply it
              + "lib_apply | " +
              # backward chaining over the whole library (the closest thing here to the paper's prover searching its
              # library): split the conjunctions, bring the bound variables in, and chain library lemmas and hypotheses.
              # grind alone failed on he_009 because it rewrites `take (i + 1)` away from the form the lemmas state
              # facts hidden in the precondition / in conjunctions (`h : f_precond a b` = `a > 0 ∧ b > 0`) are made usable:
              # unfold the precondition and split every conjunction hypothesis (he_013 needed `0 < a`)
              f"((try intros); (try unfold {pre} at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> "
              f"first | omega | lib_chain) | "
              # closed-form values: evaluate indices into constructions only (EVAL_SET), keep `take (i + 1)` and members as stated
              f"((try intros); (try simp_all only [{EVAL_SET}]); (repeat' apply And.intro) <;> (try intros) <;> "
              f"lib_chain) | "
              # lists built by appending (`acc ++ [d, x]`, the builder family): evaluate the index into the append / literal,
              # split the cases, and let grind finish on the goal as written. Not the full simplifier first: it turns
              # `acc[j]!` into `acc[j]` in the goal but not in the invariant, and grind then cannot connect them (he_005)
              f"((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, "
              f"Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | "
              # builder loops over a prefix (`acc = (l.take i).filterMap f`): one more element of the prefix, distribute the
              # map/filter over the append, substitute the invariant, split the match on `l[i]?` (he_022)
              "((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | "
              f"nlinarith | (aesop; done) | decide{defs_alt})")
    diagnose = tactic[:-1] + " | sorry)"
    if extra_simp:
        use = lambda n: f"(apply {n}; all_goals first | done | assumption | (simp_all; done) | omega | grind)"
        # first with reducible unfolding only: ``apply`` of a step lemma whose result term differs from the goal's
        # (``Int.ofNat ⌊q + 1/2⌋₊`` against ``Rat.ceil (q - 1/2)``) otherwise unfolds both until the heartbeat limit, a
        # timeout ``first`` cannot catch (he_099, GPT-5.4, 2026-12-21); the plain ``apply`` stays as the fallback
        fast = " | ".join(f"((with_reducible apply {n}); all_goals first | done | assumption | (simp_all; done) | omega | grind)"
                          for n in extra_simp)
        whole = fast + " | " + " | ".join(use(n) for n in extra_simp)
        # a step obligation is ``invariant' ∧ variant decreases``: apply the lemma to the part that is its conclusion
        both = " | ".join(f"(refine And.intro ?_ ?_ <;> first | {use(n)} | (dsimp only; omega) | omega)" for n in extra_simp)
        whole = whole + " | " + both
        groups = [f"first | {whole}"] + groups
        PORTFOLIO_CACHE[(tuple(extra_simp), defs, pre)] = groups
        return f"first | {whole} | ({tactic})", f"first | {whole} | ({diagnose})"
    PORTFOLIO_CACHE[(tuple(extra_simp), defs, pre)] = groups
    return tactic, diagnose


#: Lean's built-in hammer as a last stage of the prover (``Derivation._hammer_tactics``); FORMALLLM_HAMMER=0 turns it off
HAMMER = os.environ.get("FORMALLLM_HAMMER", "1") != "0"
#: Lean seconds the hammer may spend in one derivation (``FORMALLLM_HAMMER_BUDGET``). It closed 2 of the 267 verified
#: certificates' obligations, yet took ~30 min of each failing GPT-5.4 Verina task's hour (2026-12-18: advanced_67 1815 s,
#: advanced_78 1673 s, each with timed-out commands that also restart the REPL): past the budget it is skipped
HAMMER_BUDGET = float(os.environ.get("FORMALLLM_HAMMER_BUDGET", "600"))
#: the external-prover hammer (``refine_hammer``: premise selection -> Zipperposition -> Duper reconstruction), present
#: only when the session imports ``LeanEnv.Hammer``
ATP = "LeanEnv.Hammer" in os.environ.get("FORMALLLM_LEAN_IMPORTS", "")
#: the per-goal portfolio tries many slow alternatives (``try?``, Zipperposition) on each goal: it gets more time
PORTFOLIO_TIMEOUT = 600.0
#: restart the REPL after any command that leaves it above this many GB (``FORMALLLM_LEAN_TASK_MAX_GB``)
TASK_MAX_GB = float(os.environ.get("FORMALLLM_LEAN_TASK_MAX_GB", "10"))
#: what ``refine_portfolio`` logs for each goal it closes
PORTFOLIO_CLOSER = re.compile(r"refine_portfolio: (.+)$", re.S)


def heartbeats(proof: str, default: int) -> int:
    """The heartbeat limit of a theorem with this proof. ``refine_portfolio`` gives each alternative its own budget, but Lean
    keeps counting for the whole theorem, which then failed after every goal was closed (he_025, he_044): no limit there."""
    return 0 if "refine_portfolio" in proof else default

#: the cascade's alternatives as separate groups (see ``Derivation._portfolio``), filled by ``make_cascade``
PORTFOLIO_CACHE: Dict[tuple, List[str]] = {}


def _cascade_groups(simp: str, helpers: str, defs_alt: str, pre: str) -> List[str]:
    """The cascade's alternatives in groups, each a complete tactic of its own. A Lean resource limit (heartbeats, recursion
    depth) raised by one alternative is not caught by ``first``: it ends the whole cascade, and the alternatives after it
    never run (he_001, he_103: "deterministic timeout at whnf"). Run separately, a group that explodes cannot stop the others."""
    start = "(try dsimp only at *); (repeat' apply And.intro); all_goals (first | "
    lib_apply = "lib_apply"
    chunks = [
        f"omega | (simp_all [{simp}]; done) | (simp_all [{simp}]; omega) | (simp_all; omega) | (simp_all; done) | "
        f"(split_ifs <;> simp_all [{simp}] <;> omega) | (split <;> simp_all [{simp}]; done)",
        (helpers.rstrip(" |") if helpers else ""),
        lib_apply,
        f"((try intros); (try unfold {pre} at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> "
        f"first | omega | lib_chain) | "
        f"((try intros); (try simp_all only [{EVAL_SET}]); (repeat' apply And.intro) <;> (try intros) <;> "
        f"lib_chain)",
        f"((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, "
        f"Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind)",
        f"grind | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind)",
        # the library for grind: here and in ``refine_portfolio`` only, where it costs nothing to the goals the cascade
        # proves (he_010's loop exit: `grind` with the library, 3 s)
        f"lib_grind | (simp_all [{simp}] <;> lib_grind)",
        "((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done))",
        f"(norm_num; done) | (simp_all [{simp}]; norm_num; done) | nlinarith | (aesop; done) | decide",
        defs_alt.lstrip(" |"),
    ]
    return [start + c + ")" for c in chunks if c.strip()]


#: ``wit_search``: an existential goal (also nested, under ``∧``, either side of ``∨``) by trying witnesses: the local variables of the
#: right type (the goal's context: the witnesses of the hypotheses, once unpacked), their successors, and the numerals 0,
#: 1, 2; each choice is finished by ``assumption``, ``omega`` or a budgeted ``grind`` (a heartbeat timeout is not an
#: error a ``try`` catches: one runaway ``grind`` ended the whole search on he_020's inner loop). The cascade never
#: chooses a witness (he_020's loop init: ``∃ b < 2, ∃ a < b, ...`` holds for b = 1, a = 0). Under a heartbeat budget of
#: its own: unbounded, it ran 970 s on he_001's loop exit
WIT_SEARCH = r"""open Lean Elab Tactic Meta in
partial def Refine.witSearch (depth : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  if tgt.isForall then
    let (_, g) ← goal.intro1
    setGoals [g]
    Refine.witSearch depth
    return
  if tgt.isAppOfArity ``And 2 then
    for g in ← goal.apply (mkConst ``And.intro []) do
      setGoals [g]
      Refine.witSearch depth
    return
  if depth > 0 && tgt.isAppOfArity ``Or 2 then
    for side in [``Or.inl, ``Or.inr] do
      let s ← saveState
      try
        for g in ← goal.apply (mkConst side []) do
          setGoals [g]
          Refine.witSearch (depth - 1)
        return
      catch _ => s.restore
  if depth > 0 && tgt.isAppOfArity ``Exists 2 then
    let ty ← instantiateMVars (tgt.getArg! 0)
    let mut cands : Array Expr := #[]
    for d in (← goal.getDecl).lctx do
      if !d.isImplementationDetail && (← isDefEq d.type ty) then
        cands := cands.push d.toExpr
    -- the goal's own terms of that type (he_148: the witness is `solarPlanets.idxOf planet1`)
    let found ← IO.mkRef (#[] : Array Expr)
    forEachExpr' (← instantiateMVars (tgt.getArg! 1)) fun x => do
      let subs ← found.get
      if subs.size < 6 && !x.hasLooseBVars && !x.isFVar && !x.isRawNatLit && x.isApp && !x.isAppOf ``OfNat.ofNat
          && !(subs.contains x) then
        if ← isDefEq (← inferType x) ty then
          found.modify (·.push x)
      return true
    cands := cands ++ (← found.get)
    if ← isDefEq ty (mkConst ``Nat) then
      for c in cands do
        cands := cands.push (mkNatAdd c (mkNatLit 1))
      cands := cands ++ #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
    if ← isDefEq ty (mkConst ``Int) then
      cands := cands ++ #[toExpr (0 : Int), toExpr (1 : Int)]
    for c in cands do
      let s ← saveState
      try
        setGoals [← goal.existsIntro c]
        Refine.witSearch (depth - 1)
        return
      catch _ => s.restore
    throwError "wit_search: no witness found"
  setGoals [goal]
  evalTactic (← `(tactic| first | assumption | omega | (intros; omega) | rfl | lib_budget 5 decide | lib_budget 20 grind |
    lib_apply))

open Lean Elab Tactic in
elab "wit_search_core" : tactic => Refine.witSearch 4
macro "wit_search" : tactic => `(tactic| lib_budget 400 wit_search_core)
"""
#: a step of a loop over a prefix (issue #2, gpt-5.4 on Verina advanced_42, 2026-12-10): the invariant restates the
#: specification on ``l.take i``. ``take (i + 1)`` becomes ``take i ++ [l[i]!]``, a value named as the minimum/maximum of a
#: non-empty list becomes "a member below/above every member", pairwise/all/any over the appended ``zipIdx`` split into the
#: old part and the new element, and grind closes each conjunct (``zipIdx`` members forward to members and indices). The
#: discharger proves "this prefix is not empty" from the counter's bounds.
PREFIX_GRIND = "grind [→ Refine.mem_zipIdx_facts, → Refine.exists_zipIdx_of_mem]"
PREFIX_STEP = (
    "(try intros); (try dsimp only at *); (try casesm* _ ∧ _); "
    "(try simp (disch := first | omega | (simp only [Ne, ← List.length_eq_zero_iff, List.length_append, List.length_take, "
    "List.length_singleton, List.length_cons, List.length_map, List.length_range]; omega) | simp_all) only "
    "[Refine.take_succ_bang, Refine.min_get_pair, Refine.max_get_pair, Refine.eq_min_get_iff, Refine.eq_max_get_iff] at *); "
    "(try simp only [List.zipIdx_append, List.pairwise_append, List.all_append, List.any_append, List.length_append, "
    "List.length_take, List.length_singleton, List.zipIdx_singleton, List.mem_singleton, List.mem_append, List.all_cons, "
    "List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false, List.pairwise_singleton, List.all_eq_true, "
    "List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.zero_add, forall_eq_or_imp, forall_eq, "
    "exists_eq_or_imp, exists_eq_left] at *); "
    "(try simp (disch := omega) only [Nat.min_eq_left, Nat.min_eq_right] at *); "
    "all_goals (repeat' apply And.intro); "
    f"all_goals first | ({PREFIX_GRIND}) | (intros; (try casesm* _ ∧ _); {PREFIX_GRIND}) "
    f"| (constructor <;> intros <;> (try casesm* _ ∧ _) <;> {PREFIX_GRIND}) "
    f"| (split_ifs at * <;> (repeat' apply And.intro) <;> first | ({PREFIX_GRIND}) "
    f"| (constructor <;> intros <;> (try casesm* _ ∧ _) <;> {PREFIX_GRIND})) "
    f"| (refine List.Pairwise.imp ?_ (by assumption); intro a b hab; (try simp only [Nat.max_def] at *); "
    f"(try split_ifs at *) <;> {PREFIX_GRIND}) "
    f"| ((try simp only [Nat.max_def] at *); split_ifs at * <;> constructor <;> intros <;> (try casesm* _ ∧ _) <;> "
    f"{PREFIX_GRIND})")

CASCADE, DIAGNOSE = make_cascade()
#: the library steps as named tactics, defined once. Spelling the 90-lemma library out in every alternative made the cascade
#: ~28k characters, and parsing it took Lean ~17 s per macro (twice per certificate): a full run would take hours longer
#: The library searches run within a heartbeat budget of their own: a search that runs out fails like any tactic, and
#: ``first`` goes on to the next alternative. Without it the declaration's limit is hit, which ``first`` cannot catch, and
#: the whole cascade fails (``lib_chain`` over the grown library took 40 s on he_009 and hid the alternative after it)
LIB_MACROS = ('open Lean Elab Tactic in\n'
              'elab "lib_budget " n:num ppSpace t:tactic : tactic => do\n'
              '  let ok ← tryCatchRuntimeEx\n'
              '    (do withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := n.getNat * 1000 * 1000 }) <|\n'
              '          evalTactic t\n'
              '        pure true)\n'
              '    (fun e => if e.isRuntime then pure false else throw e)\n'
              '  unless ok do throwError "lib_budget: the heartbeat budget ran out"\n'
              f'macro "lib_grind" : tactic => `(tactic| lib_budget 40 (grind [{LIBRARY_GRIND}]))\n'
              f'macro "lib_chain" : tactic => `(tactic| lib_budget 40 (solve_by_elim (maxDepth := 6) [{LIBRARY}]))\n'
              f'macro "lib_apply" : tactic => `(tactic| first | {LIBRARY_APPLY.rstrip(" |")})\n'
              # the library's rewrites, for ``refine_portfolio``'s ``unfold_local; (try lib_simp); lib_apply`` (he_033)
              f'macro "lib_simp" : tactic => `(tactic| simp_all [{SIMP_SET}])\n'
              # ``lib_apply`` whose side goals may also need ``grind`` (a hypothesis to project from under a binder: he_001)
              f'macro "lib_apply_grind" : tactic => `(tactic| first | {LIBRARY_APPLY_GRIND.rstrip(" |")})\n'
              + WIT_SEARCH)
#: the library cascade as a named tactic in every task environment (see ``Derivation.__init__``)
AUTO_CLOSE = LIB_MACROS + f'macro "auto_close" : tactic => `(tactic| ({CASCADE}))\n'
LEMMA_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def _tactic_block(proof: str) -> str:
    """``by tac1\n  tac2`` is not a tactic block in Lean (the first tactic sits after ``by``, the others at column 2);
    people and models write it that way. Put the first tactic on its own line at the indent of the others."""
    lines = proof.splitlines()
    if len(lines) < 2 or not lines[0].startswith("by"):
        return proof
    first, rest = lines[0][2:].strip(), lines[1:]
    indents = [len(line) - len(line.lstrip()) for line in rest if line.strip()]
    indent = min(indents) if indents else 2
    if indent == 0:
        rest, indent = ["  " + line if line.strip() else line for line in rest], 2
    return "by\n" + (" " * indent + first + "\n" if first else "") + "\n".join(rest)


#: "first repeated element found at i" loop step (see ``_shape_tactics``)
FIRST_REPEAT_STEP = """obtain ⟨hres, hlt⟩ := HG
  subst hres
  obtain ⟨hle, hnd⟩ := HI
  simp only at hnd
  have hi : II < SS.toList.length := by simpa [String.length] using hlt
  dsimp only
  refine ⟨⟨by simp only [String.length] at *; omega, ?_⟩, by simp only [String.length] at *; omega⟩
  rw [Refine.second_occ_findIdx SS.toList II hi hnd HM _ (fun x j => rfl)]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (II + 1) SS.toList).count_le SS.toList[II]!
  rw [Refine.take_succ_bang SS.toList II hi, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr HM
  omega"""


#: "s[i] not in s.take i, keep searching" loop step of the same search (see ``_shape_tactics``)
FIRST_REPEAT_NONE = """obtain ⟨hres, hlt⟩ := HG
  subst hres
  obtain ⟨hle, hnd⟩ := HI
  simp only at hnd
  have hi : II < SS.toList.length := by simpa [String.length] using hlt
  dsimp only
  refine ⟨⟨by simp only [String.length] at *; omega, ?_⟩, by simp only [String.length] at *; omega⟩
  rw [Refine.take_succ_bang SS.toList II hi, List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  intro h
  exact HM (h ▸ ha)"""


#: "the first duplicate is found at II": LL.take II has no repeats (from the invariant) and LL[II]! occurs in it, so LL[II]!
#: occurs twice, its second occurrence (SOCC, idxOf plus the next idxOf) is II, and no repeated value has an earlier
#: second occurrence (``Refine.first_dup_all``); the step closes the "some LL[II]!" branch with that, the "none" branch
#: with LL.take (II + 1) staying duplicate-free (see ``_shape_tactics``)
FIRST_DUP_STEP = """(try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : II < LL.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (LL.take II) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : LL[II]! ∈ LL.take II
  · have _fd := Refine.first_dup_all LL II _hlt _hnd _hm (SOCC LL) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := Refine.first_dup_facts LL II _hlt _hnd _hm (SOCC LL) (fun v => rfl)
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | exact ⟨_fd.1, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang LL II _hlt).symm | simp [Refine.take_succ_bang LL II _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang LL II _hlt).symm | simp [Refine.take_succ_bang LL II _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang LL II _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)"""


#: "update a map, then sort its entries by key" (``insert`` = drop the key, append the pair; ``find?`` = first entry
#: with the key): the fold keeps keys unique and holds exactly the entries of MB plus those of MA whose key is not in MB
#: (``Refine.fold_insert_spec``), sorting keeps them (``List.mergeSort_perm``, ``List.pairwise_mergeSort``), and lookup in
#: a unique-key list is membership (``Refine.alist_find_some``/``alist_find_none``); then the four spec parts (Verina
#: basic_104; see ``_shape_tactics``)
MAP_UPDATE_SORT = """(try unfold PRE at HPRE)
  obtain ⟨hn1, hn2⟩ := HPRE
  obtain ⟨hU, hmem⟩ := Refine.fold_insert_spec Map.entries insert (fun m k v => rfl) MB.entries hn2 MA hn1
  rw [← HU] at hU hmem
  have hperm : (UU.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))).Perm UU.entries := List.mergeSort_perm _ _
  have hR : ((UU.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup := (hperm.map _).nodup_iff.mpr hU
  have F1 : ∀ k v, find? MA k = some v ↔ (k, v) ∈ MA.entries := Refine.alist_find_some MA.entries hn1
  have F2 : ∀ k v, find? MB k = some v ↔ (k, v) ∈ MB.entries := Refine.alist_find_some MB.entries hn2
  have FR : ∀ k v, find? (Map.mk (UU.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)))) k = some v ↔ (k, v) ∈ UU.entries :=
    fun k v => (Refine.alist_find_some _ hR k v).trans hperm.mem_iff
  have N1 : ∀ k, find? MA k = none ↔ ∀ v, (k, v) ∉ MA.entries := Refine.alist_find_none MA.entries
  have N2 : ∀ k, find? MB k = none ↔ ∀ v, (k, v) ∉ MB.entries := Refine.alist_find_none MB.entries
  have hsorted : List.Pairwise (fun a b => a.1 ≤ b.1) (UU.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))) :=
    (List.pairwise_mergeSort (le := fun a b : KK × VV => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) UU.entries).imp (fun h => by simpa using h)
  generalize UU.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)) = R at hperm hR FR hsorted ⊢
  unfold POST
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsorted
  · rw [List.all_eq_true]
    rintro ⟨k, v⟩ hx
    simp only [decide_eq_true_eq]
    exact (FR k v).mpr ((hmem k v).mpr (Or.inl hx))
  · rw [List.all_eq_true]
    rintro ⟨k, v⟩ hx
    dsimp only
    split
    · rfl
    · next h =>
      simp only [decide_eq_true_eq]
      exact (FR k v).mpr ((hmem k v).mpr (Or.inr ⟨hx, (N2 k).mp h⟩))
  · rw [List.all_eq_true]
    rintro ⟨k, v⟩ hx
    have hx' := (hmem k v).mp (hperm.mem_iff.mp hx)
    dsimp only
    split
    · next v1 h1 =>
      split
      · next v2 h2 =>
        simp only [decide_eq_true_eq]
        rcases hx' with hx' | ⟨-, hn⟩
        · have := (F2 k v).mpr hx'
          rw [h2] at this
          exact (Option.some.inj this).symm
        · exact absurd ((F2 k v2).mp h2) (hn v2)
      · next h2 =>
        simp only [decide_eq_true_eq]
        rcases hx' with hx' | ⟨hx', -⟩
        · exact absurd hx' ((N2 k).mp h2 v)
        · have := (F1 k v).mpr hx'
          rw [h1] at this
          exact (Option.some.inj this).symm
    · next h1 =>
      simp only [decide_eq_true_eq]
      rcases hx' with hx' | ⟨hx', -⟩
      · exact (F2 k v).mpr hx'
      · exact absurd hx' ((N1 k).mp h1 v)"""


#: closing step shared by the first-repeated-character tactics below: given hlt : II < SS.toList.length, hnd (no repeats in
#: SS.toList.take II) and hm (SS.toList[II]! occurs in it), ``some SS.toList[II]!`` meets the "count ≥ 2, no repeat before
#: the second occurrence" spec (``Refine.second_occ_findIdx``)
FIRST_REPEAT_SOME = """unfold POST
  dsimp only
  rw [Refine.second_occ_findIdx SS.toList II hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (II + 1) SS.toList).count_le SS.toList[II]!
  rw [Refine.take_succ_bang SS.toList II hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega"""


#: exit of "scan while s[i] is new" (result: none at the end, else some s[i]; GPT-5.4, Verina basic_27)
FIRST_REPEAT_EXIT = """obtain ⟨hle, hnd⟩ := HI
  by_cases hlt : II < SS.toList.length
  · have hm : SS.toList[II]! ∈ SS.toList.take II := by
      by_contra h; exact HG ⟨by (try simp only [String.length] at *); omega, h⟩
    have hi : ¬ II = SS.length := by (try simp only [String.length] at *); omega
    first | rw [if_neg hi] | rw [if_pos hlt]
    SOME
  · have hi : II = SS.length := by (try simp only [String.length] at *); omega
    first | rw [if_pos hi] | rw [if_neg hlt]
    rw [List.take_of_length_le (by (try simp only [String.length] at *); omega)] at hnd
    unfold POST
    dsimp only
    exact hnd"""


#: "the first index that is not a first occurrence" (``zipIdx.findIdx (j ≠ idxOf x)``) of a string with a repeat
#: (``Refine.first_nonfirst_facts``; GPT-5.4, Verina basic_27)
FIRST_NONFIRST = """obtain ⟨hlt, hnd, hm⟩ := Refine.first_nonfirst_facts SS.toList HN _ (fun x j => by simp) II HH
  (try rw [← HH])
  SOME"""


#: the ``if c < b then c else b`` fold from a nonempty list's head: a member, nothing in the list below it
#: (``Refine.foldl_ifmin_head``; HumanEval he_129). NONEMPTY proves ``LL ≠ []``
IFMIN_FOLD = """have _hne : LL ≠ [] := by
    NONEMPTY
  obtain ⟨_hm, _hl⟩ := Refine.foldl_ifmin_head (fun _ _ _ h1 h2 => by first | exact List.lt_trans h1 h2 | exact lt_trans h1 h2) (fun a => by first | exact List.lt_irrefl a | exact lt_irrefl a) (LL) _hne
  (try unfold POST)
  first
  | exact ⟨_hm, _hl⟩
  | (refine ⟨?_, fun w hw => _hl _ (List.mem_map_of_mem hw)⟩; obtain ⟨w, hw, he⟩ := List.mem_map.mp _hm; exact ⟨w, hw, he⟩)"""

#: TASK-SPECIFIC (HumanEval he_129, walks on an n×n grid): ``walksOf n k ≠ []`` for n ≥ 2, k ≥ 1, by induction on k
#: (every walk ends inside the grid, and every cell of a grid with n ≥ 2 has a neighbour)
WALKS_NONEMPTY = """have _wk : ∀ k, 1 ≤ k → (walksOf GG.length k ≠ [] ∧ ∀ w ∈ walksOf GG.length k, w.getLast!.1 < GG.length ∧ w.getLast!.2 < GG.length) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · refine ⟨?_, ?_⟩
          · simp only [walksOf, gridCells, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range, List.range_eq_nil, not_forall]
            exact ⟨0, by omega, by omega⟩
          · intro w hw
            simp only [walksOf, gridCells, List.mem_map, List.mem_flatMap, List.mem_range] at hw
            obtain ⟨c, ⟨i, hi, j, hj, rfl⟩, rfl⟩ := hw
            simp [hi, hj]
        · obtain ⟨hne, hl⟩ := ih (by omega)
          have hstep : ∀ p : Nat × Nat, p.1 < GG.length → p.2 < GG.length → ∃ q, q ∈ stepsFrom GG.length p := by
            intro p hp1 hp2
            by_cases hj : p.2 + 1 < GG.length
            · exact ⟨(p.1, p.2 + 1), by simp [stepsFrom, gridCells, hp1, hj]⟩
            · exact ⟨(p.1, p.2 - 1), by simp [stepsFrom, gridCells, hp1]; omega⟩
          refine ⟨?_, ?_⟩
          · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
            obtain ⟨q, hq⟩ := hstep w.getLast! (hl w hw).1 (hl w hw).2
            intro h
            rw [walksOf, List.flatMap_eq_nil_iff] at h
            have := h w hw
            rw [List.map_eq_nil_iff] at this
            rw [this] at hq; simp at hq
          · intro w' hw'
            rw [walksOf, List.mem_flatMap] at hw'
            obtain ⟨w, hw, hw'⟩ := hw'
            rw [List.mem_map] at hw'
            obtain ⟨q, hq, rfl⟩ := hw'
            simp only [stepsFrom, gridCells, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hq
            obtain ⟨⟨i, hi, j, hj, rfl⟩, -⟩ := hq
            simp [hi, hj]
    have _h2 : 2 ≤ GG.length := by (try unfold PRE at h_precond); first | exact h_precond.1 | omega
    have _hk : 1 ≤ KK := by (try unfold PRE at h_precond); first | exact h_precond.2.2.2 | omega
    simpa using (_wk KK _hk).1"""

#: most frequent items paired with their count: dedup, keep those whose count is the maximal count
#: (``Refine.mode_pairs_spec``; HumanEval he_111). XX is the list
MODE_PAIRS = """(try unfold POST)
  generalize XX = _ws
  exact Refine.mode_pairs_spec _ws _ (Refine.count_le_foldl_max _ws).1 (Refine.count_le_foldl_max _ws).2"""

#: exit of the scan that splits a balanced bracket sequence into minimal groups (``Refine.groups_exit``; he_001)
GROUPS_EXIT = """have _hF := HPRE
  obtain ⟨_hle, _hfl, _hg, _hc⟩ := HH
  have _hi : II = (FF).length := by omega
  rw [_hi] at _hfl
  exact Refine.groups_exit 'OO' 'CC' _ CUR GRP _hF ⟨le_refl _, _hfl, _hg, _hc⟩"""

#: a step of the same scan: the current group closes when its counts meet, else it grows (``Refine.groups_step_close``,
#: ``groups_step_open``; he_001)
GROUPS_STEP = """(try dsimp only)
  first
  | exact ⟨Refine.groups_step_close 'OO' 'CC' _ II CUR GRP HPRE HG HH HC, by omega⟩
  | exact ⟨Refine.groups_step_open 'OO' 'CC' _ II CUR GRP HPRE HG HH HC, by omega⟩"""

#: the maximum of a filtered range (``Refine.max_get_spec``): a member, so it meets the filter, and above every member;
#: the list is nonempty by a prime divisor of NN (he_059) or by simp. GPT-5.4's he_059 design
MAX_FILTER = """have _hne : (LL) ≠ [] := by
    first
    | WITNESS
    | simp_all
  obtain ⟨_hm, _hle⟩ := Refine.max_get_spec (LL) _hne
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at _hm _hle
  (try unfold POST)
  (repeat' apply And.intro) <;>
    first
    | exact _hm.2.1
    | exact _hm.2.2
    | exact _hm.2
    | (intro _q _h1 _h2 _h3; exact _hle _q ⟨_h1, _h2, _h3⟩)
    | (intros; apply _hle; simp_all)"""
MAX_FILTER_PRIME_WITNESS = ("(obtain ⟨_p, _hp, _hpd⟩ := Nat.exists_prime_and_dvd (show NN ≠ 1 by (try unfold PRE at h_precond); omega)\n"
    "       have _hpn := Nat.le_of_dvd (by (try unfold PRE at h_precond); omega) _hpd\n"
    "       exact List.ne_nil_of_mem (a := _p) (by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; "
    "exact ⟨by omega, _hp, _hpd⟩))")

#: the nearest integer, ties away from zero (``Refine.round_nearest_of``): floor facts for every ``⌊X⌋₊``, then the
#: four bounds by linarith (he_099, GPT-5.4's "fractional part below 1/2" cases)
ROUND_NEAREST = """(try unfold POST); (try dsimp only)
  PREP
  refine Refine.round_nearest_of _ _ ?_ ?_ ?_ ?_ <;> (try simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_sub, Nat.cast_add, Nat.cast_one]) <;> intros <;> linarith"""

#: the least element of a nonempty list as ``min?.get!`` (he_129, GPT-5.4's ``min(...)``), nothing below it
MIN_GET = """have _hne : (LL) ≠ [] := by
    NONEMPTY
  have _hm := Refine.min_get_mem (LL) _hne
  (try unfold POST)
  first
  | exact ⟨_hm, fun x hx => Refine.min_get_le_of_mem _ _ hx⟩
  | (refine ⟨?_, fun w hw => not_lt.mpr (Refine.min_get_le_of_mem _ _ (List.mem_map_of_mem hw))⟩
     obtain ⟨w, hw, he⟩ := List.mem_map.mp _hm
     exact ⟨w, hw, he⟩)"""

def _group_before(text: str, end: int) -> Optional[str]:
    """The parenthesized term that closes at ``text[end]`` (a ``)``), without its parentheses."""
    depth, j = 0, end
    while j >= 0:
        depth += {")": 1, "(": -1}.get(text[j], 0)
        if depth == 0:
            return text[j + 1:end]
        j -= 1
    return None


#: the membership facts of a comprehension, unfolded (``List.mem_range'_1``: ``range'`` with step 1 as two bounds)
MEMBERSHIP = ("List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1, List.mem_filter, List.mem_cons, "
              "decide_eq_true_eq")

#: the value of ``(L).max?`` / ``(L).min?`` (Python's ``max(l) if l else None``): split on ``Refine.opt_max_cases``, then
#: the facts are filter membership (gpt-4.1, he_136, 2026-12-28)
OPTION_EXTREMUM_STEP = "rcases Refine.opt_@K_cases (@L) with ⟨_oe@N, _on@N⟩ | ⟨_oa@N, _oe@N, _om@N, _ol@N⟩"

#: the value ``(L).min?.get!`` of a comprehension L (a minimum over a nested range): L is nonempty, the value is a member
#: below every member; with membership unfolded, the witnesses are the range variables in either order (gpt-4.1, he_114,
#: 2026-12-28: `min([sum(nums[i:j]) for i in range(n) for j in range(i + 1, n + 1)])`)
EXTREMUM_GET = """have _hne : (LL) ≠ [] := by
    first
    | ((try unfold PRE at h_precond); have _hl := List.length_pos_iff.mpr h_precond; simp only [ne_eq, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff, List.range'_eq_nil_iff, not_forall]; exact ⟨0, _hl, by omega⟩)
    | ((try unfold PRE at *); simp_all)
  have _hm := Refine.MEM (LL) _hne
  have _hle := fun x hx => Refine.LE (LL) x hx
  generalize (LL).KIND?.get! = _M at _hm _hle ⊢
  simp only [MEMBERSHIP] at _hm _hle
  (try unfold POST); (try dsimp only)
  first
  | (refine ⟨?_, ?_⟩ <;> first | (obtain ⟨_x1, _h1, _x2, _h2, _he⟩ := _hm; first | exact ⟨_x2, by omega, _x1, by omega, _he⟩ | exact ⟨_x1, by omega, _x2, by omega, _he⟩) | (intro _a _ha _b _hb; apply _hle; first | exact ⟨_b, by omega, _a, ⟨by omega, by omega⟩, rfl⟩ | exact ⟨_a, by omega, _b, ⟨by omega, by omega⟩, rfl⟩))
  | (refine ⟨?_, ?_⟩ <;> first | (obtain ⟨_x1, _h1, _he⟩ := _hm; exact ⟨_x1, by omega, _he⟩) | (intro _a _ha; apply _hle; exact ⟨_a, by omega, rfl⟩))
  | aesop (add safe (by omega))"""


#: the least of the members whose key is the largest (``(l.filter (fun w => f w = (l.map f).max?.get!)).min?.get!``,
#: the argmax with the least as tie-break; gpt-4.1, he_158, 2026-12-28): the maximum's facts, then the minimum's
ARGMAX_LEAST = """(try unfold POST)
  have _hM := Refine.max_get_mem (MAPL) (by simp_all)
  have _hMle := fun x hx => Refine.le_max_get_of_mem (MAPL) x hx
  generalize (MAPL).max?.get! = _M at _hM _hMle ⊢
  simp only [List.mem_map] at _hM _hMle
  have _hne : (FILTL) ≠ [] := by obtain ⟨_w, _hw, _he⟩ := _hM; exact List.ne_nil_of_mem (a := _w) (by simp [_hw, _he])
  have _hm := Refine.min_get_mem _ _hne
  have _hle := fun x hx => Refine.min_get_le_of_mem (FILTL) x hx
  generalize (FILTL).min?.get! = _r at _hm _hle ⊢
  simp only [List.mem_filter, decide_eq_true_eq] at _hm _hle
  first
  | (right; exact ⟨_hm.1, fun w hw => _hm.2 ▸ _hMle _ ⟨w, hw, rfl⟩, fun w hw he => not_lt.mpr (_hle w ⟨hw, he.trans _hm.2⟩)⟩)
  | (exact ⟨_hm.1, fun w hw => _hm.2 ▸ _hMle _ ⟨w, hw, rfl⟩, fun w hw he => not_lt.mpr (_hle w ⟨hw, he.trans _hm.2⟩)⟩)
  | aesop"""


def _group_after(text: str, start: int) -> Optional[str]:
    """The parenthesized term that opens at ``text[start]`` (a ``(``), without its parentheses."""
    depth = 0
    for j in range(start, len(text)):
        depth += {"(": 1, ")": -1}.get(text[j], 0)
        if depth == 0:
            return text[start + 1:j]
    return None


def _top_args(text: str) -> List[str]:
    """``f a (b c) d`` split at its top-level spaces: ``["f", "a", "(b c)", "d"]``."""
    out, depth, cur = [], 0, ""
    for ch in text.strip():
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if ch == " " and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    return out + ([cur] if cur else [])


#: a search from the right, ``((List.range' A N).reverse.find? P)`` (Python's `next((i for i in range(b, a, -1) if
#: p(i)), None)`; gpt-4.1, he_118, 2026-12-28): split on ``Refine.find_reverse_range'_cases`` (not found, or found the
#: largest), rewrite the search, then the property's own bounds give the indices outside the range
REVERSE_FIND = """rcases Refine.CASES with ⟨_h1, _h2⟩ | ⟨_b, _h1, _h2, _h3, _h4, _h5⟩ <;>
  (try unfold POST) <;> (try dsimp only) <;> rw [_h1] <;>
  simp only [decide_eq_false_iff_not, decide_eq_true_eq, ne_eq, reduceCtorEq, not_false_eq_true, if_true, if_false, not_true_eq_false, Option.getD_some, Option.get!_some, Option.isSome_some, Option.isSome_none, String.singleton_ne_empty, true_iff, false_iff, true_implies, false_implies, and_true, true_and, not_forall, not_not] at *
  all_goals first
  | (simp_all; done)
  | (intro _i _hi _hp; exact _h2 _i (by have _hh := _hp; (try simp only [] at _hh); (try simp at _hh); (try casesm* _ ∧ _); omega) (by have _hh := _hp; (try simp only [] at _hh); (try simp at _hh); (try casesm* _ ∧ _); omega) _hp)
  | (refine ⟨⟨_b, by omega, _h4⟩, _b, by omega, _h4, rfl, fun _j _hj _hbj _hp => _h5 _j _hbj (by have _hh := _hp; (try simp at _hh); (try casesm* _ ∧ _); omega) _hp⟩)
  | (refine ⟨_b, by omega, _h4, rfl, fun _j _hj _hbj _hp => _h5 _j _hbj (by have _hh := _hp; (try simp at _hh); (try casesm* _ ∧ _); omega) _hp⟩)
  | aesop (add safe (by omega))"""

#: a Boolean search equal to a bounded `∃` (``(List.range n).any (fun i => (List.range' a m).any (fun l => ...))`` for
#: ``result = true ↔ ∃ i < n, ∃ l ≤ ..., ...``; gpt-4.1, he_132, 2026-12-28): the searches read as bounded quantifiers,
#: then the two sides agree component by component up to the bounds (omega)
BOUNDED_ANY = """(try unfold POST); (try dsimp only)
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, Bool.decide_or, Bool.or_eq_true, String.length_toList, or_iff_not_imp_left, Nat.pos_iff_ne_zero, ne_eq, exists_prop, and_assoc]
  first
  | (refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => ?_; constructor <;> (intro _h; refine ⟨by omega, ?_⟩ <;> try (refine ⟨by omega, ?_⟩)) <;> first | exact _h.2.2 | exact _h.2 | (refine ⟨_h.2.1, ?_⟩; exact _h.2.2.2) | aesop (add safe (by omega)))
  | (refine exists_congr fun _ => ?_; constructor <;> (intro _h; refine ⟨by omega, ?_⟩ <;> try (refine ⟨by omega, ?_⟩)) <;> first | exact _h.2.2 | exact _h.2 | (refine ⟨_h.2.1, ?_⟩; exact _h.2.2.2) | aesop (add safe (by omega)))"""


#: a substring ``(l.drop i).take n`` tested with all of its prefixes: the two sides name the same ``i`` and ``n``, the
#: bounds by omega, a prefix written over ``l.drop i`` or over the substring (gpt-4.1, he_132, 2026-12-31)
SUBSTRING_ANY = """unfold POST; (try dsimp only)
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, n, hn, hb, hk⟩
    exact ⟨i, hi, n, by omega, by omega, hb, fun k h1 h2 => by first | exact hk k (by omega) | (have := hk k (by omega); rwa [List.take_take, min_eq_left (by omega)])⟩
  · rintro ⟨i, hi, n, h1, h2, hb, hk⟩
    exact ⟨i, hi, n, by omega, hb, fun k h => by first | exact hk k (by omega) (by omega) | (have := hk k (by omega) (by omega); rwa [List.take_take, min_eq_left (by omega)] at this)⟩"""


BOUNDED_CONTEXT = ("simp (config := { contextual := true }) only [List.take_take, min_eq_left_of_lt, Nat.min_eq_left, "
                   "Nat.le_of_lt, and_true, true_and, implies_true]")


def search_tactics(statement: str, post: str) -> List[str]:
    """Tactics for a value found by a search: from the right over a range (``REVERSE_FIND``), or a Boolean
    ``any`` over ranges (``BOUNDED_ANY``)."""
    out = []
    for m in re.finditer(r"\)\.reverse\.find\? \(", statement):
        source = _group_before(statement, m.start())
        pred = _group_after(statement, m.end() - 1)
        if not pred or not source:
            continue
        for name, value in reversed(re.findall(r"let (\w+) := ([^;]+);", statement[:m.start()])):
            # the statement's own `let w := word.toList; ...`: the names are not in scope where the cases are split
            pred = re.sub(rf"(?<![\w.]){name}(?![\w])", f"({value.strip()})", pred)
            source = re.sub(rf"(?<![\w.]){name}(?![\w])", f"({value.strip()})", source)
        args = _top_args(source)
        if args[0] == "List.range'" and len(args) == 3:
            cases = f"find_reverse_range'_cases ({pred}) {args[1]} {args[2]}"
        elif args[0] == "List.range" and len(args) == 2:
            cases = f"find_reverse_range_cases ({pred}) {args[1]}"
        else:
            continue
        out.append(REVERSE_FIND.replace("CASES", cases).replace("POST", post))
        break
    if re.search(r"\(List\.range'? [^\n]*\)\.any \(fun", statement):
        out.append(BOUNDED_ANY.replace("POST", post))
        # a bound the binder states (`∀ k, k < len → ...`) used inside it: `(l.take len).take k` is `l.take k`
        # (gpt-4.1, he_132, 2026-12-29: a substring and its prefixes)
        out.append(BOUNDED_ANY.replace("POST", post).replace("\n  first\n", "\n  " + BOUNDED_CONTEXT + "\n  first\n", 1))
        out.append(SUBSTRING_ANY.replace("POST", post))
    return out


def _binder_groups(binders: str) -> List[Tuple[str, str]]:
    """``(name : type) ...`` as pairs."""
    out, depth, begin = [], 0, 0
    for k, c in enumerate(binders):
        if c == "(":
            if depth == 0:
                begin = k + 1
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0 and " : " in binders[begin:k]:
                out.append(tuple(binders[begin:k].split(" : ", 1)))
    return out


def running_extremum_tactics(statement: str, binders: str) -> List[str]:
    """The step ``(i + 1, acc ++ [max m xs[i]], max m xs[i])`` of a loop that lists the running maximum (minimum) of ``xs``
    (``Refine.running_max_step``, ``Refine.forall_lt_append_one``), under the invariant ``acc.length = i``, ``acc[j]!`` is
    the extremum of ``xs.take (j + 1)`` for ``j < i``, ``m = acc[i - 1]!``. The step's values may be named by earlier binds,
    and ``xs[i]`` may stand for the maximum under ``m ≤ xs[i]`` (gpt-4.1, he_009, 2026-12-31)."""
    inv = re.search(r"∀ (?P<j>\w+), \((?P=j) < (?P<i>\w+)\) → \(\((?P<acc>\w+)\[(?P=j)\]! ∈ \((?P<xs>\w+)\.take \((?P=j) \+ 1\)\)\) ∧ "
                    r"\(∀ (?P<x>\w+) ∈ \((?P=xs)\.take \((?P=j) \+ 1\)\), "
                    r"(?:(?P<up>(?P=x) ≤ (?P=acc)\[(?P=j)\]!)|(?P=acc)\[(?P=j)\]! ≤ (?P=x))\)\)", binders)
    if not inv or f"{inv.group('i')} + 1" not in statement + binders:
        return []
    i, acc, xs = inv.group("i"), inv.group("acc"), inv.group("xs")
    best = re.search(rf"\((\w+) = {acc}\[[^\]]*\]!\)", binders)
    if not best:
        return []
    m, kind = best.group(1), "max" if inv.group("up") else "min"
    bound = f"x ≤ {m}" if kind == "max" else f"{m} ≤ x"
    entry = "x ≤ v" if kind == "max" else "v ≤ x"
    # (``j = i`` between two variables: turned round first, so that the invariant's ``i`` stays)
    named = "; ".join(f"(try replace {n} := {n}.symm); (try subst {n})" if re.fullmatch(r"\(?\w+ = [A-Za-z_]\w*\)?", t)
                      else f"(try subst {n})" for n, t in reversed(_binder_groups(binders))
                      if re.fullmatch(r"h\d+", n) and re.match(r"\(?\w+ = ", t))
    return [f"""(try dsimp only)
  (try casesm* _ ∧ _)
  {named or "skip"}
  have hall_ := ‹∀ j, j < {i} → _ ∧ _›
  have hprev_ : {m} ∈ {xs}.take {i} ∧ ∀ x ∈ {xs}.take {i}, {bound} := by
    have h_ := hall_ ({i} - 1) (by omega)
    rw [show {i} - 1 + 1 = {i} by omega] at h_
    have hm_ : {m} = {acc}[{i} - 1]! := by
      first
      | assumption
      | (apply_assumption; omega)
      | (rw [← ‹{acc}.length = {i}›]; first | assumption | (apply_assumption; omega))
      | (simp_all; done)
    rw [hm_]; exact h_
  have hstep_ := Refine.running_{kind}_step {xs} {i} {m} (by omega) hprev_
  (try rw [{kind}_eq_right (by omega)] at hstep_)
  have hnew_ := Refine.forall_lt_append_one (P := fun j v => v ∈ {xs}.take (j + 1) ∧ ∀ x ∈ {xs}.take (j + 1), {entry}) {acc} _ {i} (by assumption) hall_ hstep_
  (repeat' apply And.intro) <;> first | omega | exact hnew_ | (simp_all [List.getElem!_eq_getElem?_getD]; done) | (intros; simp [List.getElem!_eq_getElem?_getD, ← ‹{acc}.length = {i}›])"""]


def closest_sorted_tactics(statement: str, post: str, pre: str) -> List[str]:
    """The closest pair as the adjacent pair with the least gap of the sorted list, ``pairs.foldl (fun best p => if p.2 -
    p.1 < best.2 - best.1 then p else best) pairs[0]`` (``Refine.foldl_argmin_spec``,
    ``Refine.closest_adjacent_of_sorted``; gpt-4.1, he_020, 2026-12-31)."""
    if not re.search(r"\.foldl \(fun (\w+) (\w+) => if \(?\2\.2 - \2\.1\)? < \(?\1\.2 - \1\.1\)? then \2 else \1\)", statement):
        return []
    sort = re.search(r"(?<![\w.])(\w+)\.mergeSort(?! \()", statement)
    if not sort:
        return []
    xs = sort.group(1)
    pairs = f"((List.range ({xs}.mergeSort.length - 1)).map (fun i => ({xs}.mergeSort[i]!, {xs}.mergeSort[i + 1]!)))"
    return [f"""(try unfold {pre} at h_precond)
  have hsl_ : {xs}.mergeSort.length = {xs}.length := List.length_mergeSort _
  unfold {post}
  dsimp only
  have hne_ : {pairs} ≠ [] := by
    apply List.ne_nil_of_length_pos; simp only [List.length_map, List.length_range]; omega
  have hin_ : {pairs}[0]! ∈ {pairs} := by
    rw [getElem!_pos _ 0 (List.length_pos_iff.mpr hne_)]; exact List.getElem_mem _
  have hd_ : ∀ d, {pairs}.headD d = {pairs}[0]! := fun d => by
    rw [getElem!_pos _ 0 (List.length_pos_iff.mpr hne_), ← List.head_eq_getElem hne_]
    generalize {pairs} = l_ at hne_ ⊢; cases l_ <;> [exact absurd rfl hne_; rfl]
  (try simp only [hd_])
  generalize {pairs}[0]! = z_ at *
  have hf_ := Refine.foldl_argmin_spec (fun p : ℚ × ℚ => p.2 - p.1) {pairs} z_
  generalize List.foldl _ _ _ = r_ at *
  obtain ⟨k_, hk_, rfl⟩ := List.mem_map.mp ((List.mem_cons.mp hf_.1).elim (fun h => h ▸ hin_) id)
  have hk'_ := List.mem_range.mp hk_
  exact Refine.closest_adjacent_of_sorted {xs} k_ (by omega) (fun j hj => hf_.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))"""]


def chunk_tactics(statement: str, post: str, pre: str, prelude: str) -> List[str]:
    """A string built from the chunks of ``s`` of a fixed length k, ``String.mk (((range' 0 ⌈n / k⌉ k).map (fun i => (s.drop
    i).take k)).flatMap g)``, against a recursive function F of the task that reads k elements at a time, ``F result.toList =
    s.toList``: induction on the length, one chunk per step (``Refine.chunks_step``; gpt-4.1, he_038, 2026-12-31)."""
    spec = re.search(r"(\w+) result\.toList = (\w+)\.toList", prelude.split(f"def {post}", 1)[-1])
    if not spec or "String.mk" not in statement:
        return []
    fun, s = spec.groups()
    value = _group_after(statement, statement.index("String.mk") + len("String.mk "))
    cut = re.search(rf"List\.range' 0 \(\({s}\.length \+ (\d+)\) / (\d+)\) (\d+)", value or "")
    if not cut or not (int(cut.group(1)) + 1 == int(cut.group(2)) == int(cut.group(3)) <= 5):
        return []
    k = int(cut.group(3))
    body = value.replace(cut.group(0), f"List.range' 0 ((l.length + ({k} - 1)) / {k}) {k}").replace(f"{s}.toList", "l").replace(f"{s}.length", "l.length")
    names = "abcde"[:k]
    split = "t"
    for c in reversed(names):
        split = f"_ | ⟨{c}, {split}⟩"
    short = "\n".join(f"      · simp [{fun}, Refine.chunks_step]" for _ in range(k))
    return [f"""unfold {post}
  have key_ : ∀ (n : ℕ) (l : List Char), l.length ≤ n → {fun} ({body}) = l := by
    intro n
    induction n with
    | zero => intro l h; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; simp [{fun}]
    | succ n ih =>
      intro l h
      rcases l with {split}
{short}
      · rw [Refine.chunks_step {k} (by omega) _ (by simp)]
        have := ih t (by simp at h; omega)
        simpa [{fun}] using this
  have := key_ _ {s}.toList le_rfl
  rw [String.length_toList] at this
  rw [Refine.string_toList_mk]; exact this"""]


def extremum_tactics(statement: str, post: str, pre: str) -> List[str]:
    """Tactics for a value that is a list's maximum or minimum: an ``Option`` (``max?``) or a comprehension's
    ``max?.get!``/``min?.get!`` (see ``OPTION_EXTREMUM_STEP``, ``EXTREMUM_GET``)."""
    out = []
    steps = []
    for m in re.finditer(r"\)\.(max|min)\?(?!\.get!)(?![\w.])", statement):
        ll = _group_before(statement, m.start())
        if ll and len(steps) < 3:
            steps.append(OPTION_EXTREMUM_STEP.replace("@N", str(len(steps))).replace("@K", m.group(1)).replace("@L", ll))
    if steps:
        eqs = ", ".join(f"_oe{k}" for k in range(len(steps)))
        out.append(f"(try unfold {post}); (try dsimp only)\n  " + " <;>\n  ".join(steps)
                   + f" <;>\n  (try simp only [{eqs}]) <;>\n  simp_all [List.filter_eq_nil_iff, List.mem_filter]")
    for m in re.finditer(r"\)\.min\?\.get!", statement):
        ll = _group_before(statement, m.start())
        inner = [k.start() for k in re.finditer(r"\)\.max\?\.get!", ll or "")]
        if ll and ".filter (fun" in ll and len(inner) == 1:
            mapl = _group_before(ll, inner[0])
            if mapl and ".map (fun" in mapl:
                filt = ll.replace(f"({mapl}).max?.get!", "_M")
                out.append(ARGMAX_LEAST.replace("MAPL", mapl).replace("FILTL", filt).replace("POST", post))
                break
    for m in re.finditer(r"\)\.(max|min)\?\.get!", statement):
        ll = _group_before(statement, m.start())
        if not ll or not re.search(r"flatMap|List\.range|\.map \(fun", ll) or "?.get!" in ll:
            continue
        kind = m.group(1)
        mem, le = ("max_get_mem", "le_max_get_of_mem") if kind == "max" else ("min_get_mem", "min_get_le_of_mem")
        out.append(EXTREMUM_GET.replace("MEMBERSHIP", MEMBERSHIP).replace("MEM", mem).replace("LE", le)
                   .replace("KIND", kind).replace("LL", ll).replace("POST", post).replace("PRE", pre))
        break
    return out


#: one step of Kadane's minimum-subarray loop (``Refine.kadane_min_step``): the four slice-sum facts of the invariant at
#: i + 1 for curr' = min l[i] (curr + l[i]) and best' = min best curr' (he_114, GPT-5.4's design)
KADANE_MIN = """obtain ⟨_k1, _k2, _k3, _k4⟩ := Refine.kadane_min_step LL II CC BB (by omega) (by PROJ) (by PROJ) (by PROJ) (by PROJ)
  (try unfold POST); (try dsimp only)
  (repeat' apply And.intro) <;> first | exact _k1 | exact _k2 | exact _k3 | exact _k4 | omega | assumption"""

#: proof of the longest-increasing-run postcondition for the window-maximum program (see ``_shape_tactics``)
WINDOW_MAX = """have hn : 0 < NUMS.length := List.length_pos_iff.mpr HNE
  have HNEmem : 1 ∈ ((List.range NUMS.length).flatMap (fun start => ((List.range' (start + 1) ((NUMS.length + 1) - (start + 1))).filter (fun stop => (List.range ((stop - start) - 1)).all (fun i => NUMS[start + i]! < NUMS[(start + i) + 1]!))).map (fun stop => stop - start))) :=
    (Refine.mem_windows NUMS 1).mpr ⟨0, 1, by omega, by omega, fun i hi => by omega, rfl⟩
  obtain ⟨hmem, hmax⟩ := Refine.max_get_spec _ (List.ne_nil_of_mem HNEmem)
  generalize Option.get! (List.max? _ : Option ℕ) = M at hmem hmax ⊢
  rw [Refine.mem_windows] at hmem
  have win : ∀ s e, s < e → e ≤ NUMS.length → (∀ i, i < e - s - 1 → NUMS[s + i]! < NUMS[s + i + 1]!) → e - s ≤ M :=
    fun s e a b c => hmax _ ((Refine.mem_windows NUMS _).mpr ⟨s, e, a, b, c, rfl⟩)
  obtain ⟨s, e, hse, hen, hinc, rfl⟩ := hmem
  unfold POST
  refine ⟨fun h => absurd h HNE, fun _ => ?_, ?_⟩
  · simp only [List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq]
    refine ⟨s, by omega, by omega, fun i hi => ?_, ?_, ?_⟩
    · have := hinc i (by omega); simpa [Nat.add_assoc] using this
    · by_contra hc
      push_neg at hc
      have := win (s - 1) e (by omega) hen (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have := hc.2; rw [show s - 1 + 0 = s - 1 by omega, show s - 1 + 0 + 1 = s by omega]; omega
        · have := hinc (i - 1) (by omega)
          rw [show s - 1 + i = s + (i - 1) by omega]; exact this)
      omega
    · by_contra hc
      push_neg at hc
      have := win s (e + 1) (by omega) (by omega) (fun i hi => by
        rcases Nat.lt_or_ge i (e - s - 1) with hlt | hge
        · exact hinc i hlt
        · have := hc.2; rw [show s + i = e - 1 by omega, show e - 1 + 1 = e by omega]
          rw [show s + (e - s) - 1 = e - 1 by omega, show s + (e - s) = e by omega] at this; exact this)
      omega
  · simp only [List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    intro st hst
    by_contra hc
    push_neg at hc
    have := win st (st + (e - s) + 1) (by omega) (by omega) (fun i hi => by
      have := hc i (by omega); omega)
    omega"""


@dataclass(frozen=True)
class HelperLemma:
    """A fact a step brings along because the cascade cannot find it (the paper's authors supplied such lemmas to Coq by
    hand). Lean proves it like any theorem, so a false lemma is rejected; an accepted one joins the simp set."""
    name: str
    statement: str
    proof: str                        # ``by …`` or a term

    def source(self) -> str:
        return f"set_option maxHeartbeats {heartbeats(self.proof, 400000)} in\ntheorem {self.name} : {self.statement} := {self.proof}\n"

    @staticmethod
    def from_json(data: dict) -> "HelperLemma":
        try:
            name, statement, proof = str(data["name"]), str(data["statement"]), str(data["proof"])
        except (KeyError, TypeError) as missing:
            raise IllFormed(f"a helper lemma needs name, statement and proof ({missing})")
        if not LEMMA_NAME.fullmatch(name):
            raise IllFormed(f"{name!r} is not a usable lemma name")
        if not statement.strip() or not proof.strip():
            raise IllFormed("a helper lemma needs a statement and a proof")
        proof = proof.strip()
        if proof.startswith(":="):
            proof = proof[2:].strip()
        if not proof.startswith("by"):
            proof = "by " + proof
        return HelperLemma(name, statement, _tactic_block(proof))


#: ``plausible`` needs instances for long implications; the default size limit is too small for them.
#: A fixed seed: the same wrong step gets the same counter-example in every run (a result must be replayable).
#: small inputs only (``maxSize``, default 100): a counter-example is almost always small, and a specification that
#: enumerates subsequences (Verina's LCS / LIS) took 1000-2100 s and pushed the machine into swap at the default size
PLAUSIBLE_CONFIG = "(config := { randomSeed := some 20261008, numInst := 200, maxSize := 10 })"
#: the counter-example search's own time limit (it is feedback, not proof)
PLAUSIBLE_TIMEOUT = 30.0
# `max(L)` (``L.max?.get!``) of a non-empty list of ints is in `L` and bounds it, as the spec's `any`/`contains` and
# `all` say. Proved inside the tactic, not in ``lemmas.py``: the verdict cache is keyed on the library's text, so a new
# library lemma makes every cached verdict cold, and tasks proved near the obligation timeout then fail (Verina
# advanced_13/28/29/45/46/75, 2026-11-25)
MAX_OF_LIST = ("have hmax : ∀ (L : List Int), L ≠ [] → L.any (fun s => s == L.max?.get!) = true ∧ "
               "L.all (fun s => decide (s ≤ L.max?.get!)) = true := fun L h => by "
               "rw [Refine.max_get_eq_foldl_int]; obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h; "
               "have hs := Refine.foldl_max_seed_spec (a :: t) a (by simp); simp only [List.headD_cons]; "
               "refine ⟨?_, hs.2⟩; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨_, hs.1, rfl⟩\n"
               "     have hmaxc : ∀ (L : List Int), L ≠ [] → L.contains L.max?.get! = true ∧ "
               "L.all (fun s => decide (s ≤ L.max?.get!)) = true := fun L h => "
               "⟨by simpa [List.contains_iff_exists_mem_beq, List.any_eq_true] using (hmax L h).1, (hmax L h).2⟩")


def _arg_before(text: str, suffix: str) -> str:
    """The parenthesised term right before the first ``suffix`` in ``text`` (``((range n).map f).min?.get!`` ->
    ``((range n).map f)``), or "" when it is not one bracketed term."""
    end = text.find(suffix)
    if end <= 0 or text[end - 1] != ")":
        return ""
    depth = 0
    for k in range(end - 1, -1, -1):
        depth += {")": 1, "(": -1}.get(text[k], 0)
        if depth == 0:
            return text[k:end]
    return ""


def _result_type(prelude: str, post: str) -> str:
    """The type of ``result`` in the postcondition's signature (``(result: ℚ × ℚ)`` -> ``ℚ × ℚ``), or ""."""
    head = prelude.split(f"def {post} ", 1)
    if len(head) < 2:
        return ""
    start = head[1].split(":=", 1)[0].find("(result")
    if start < 0:
        return ""
    text, depth = head[1][start:], 0
    for k, ch in enumerate(text):
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth == 0:
            return text[1:k].split(":", 1)[1].strip()
    return ""


#: the order step of the argmin/argmax ``foldl`` facts (``_argbest_tactic``): (the bound's direction, the new element
#: kept: the old bound through it, the old one kept: the new element through it)
ARGBEST_STEPS = {
    "<": ("k R ≤ k x", "le_trans (h2 a (by simp)) (le_of_lt hab)", "le_trans (h2 b (by simp)) (not_lt.mp hab)"),
    "≤": ("k R ≤ k x", "le_trans (h2 a (by simp)) hab", "le_trans (h2 b (by simp)) (le_of_lt (not_le.mp hab))"),
    ">": ("k x ≤ k R", "le_trans (le_of_lt hab) (h2 a (by simp))", "le_trans (not_lt.mp hab) (h2 b (by simp))"),
    "≥": ("k x ≤ k R", "le_trans hab (h2 a (by simp))", "le_trans (le_of_lt (not_le.mp hab)) (h2 b (by simp))"),
}


def _argbest_tactic(post: str, pre: str, rtype: str, best: str, p: str, key: str, op: str) -> str:
    """The argmin/argmax ``foldl`` facts proved for any key (the ``if`` takes any ``Decidable`` instance: the task's own
    and the order's differ, and unifying them ran out of heartbeats), applied to the statement's fold."""
    bound, kept_new, kept_old = ARGBEST_STEPS[op]
    facts = ("have hargf_ : ∀ {β : Type} [LinearOrder β] (k : ELT → β) (l : List ELT) (b R : ELT) "
             "{dec : ∀ best p : ELT, Decidable (k p OP k best)}, "
             "l.foldl (fun best p => @ite _ (k p OP k best) (dec best p) p best) b = R → "
             "(R = b ∨ R ∈ l) ∧ ∀ x ∈ b :: l, BOUND := by\n"
             "    intro β _ k l b R dec h\n"
             "    subst h\n"
             "    induction l generalizing b with\n"
             "    | nil => simp\n"
             "    | cons a t ih =>\n"
             "      simp only [List.foldl_cons]\n"
             "      by_cases hab : k a OP k b\n"
             "      · rw [if_pos hab]\n"
             "        obtain ⟨h1, h2⟩ := ih a\n"
             "        refine ⟨Or.inr (by rcases h1 with h1 | h1 <;> simp [h1]), fun x hx => ?_⟩\n"
             "        simp only [List.mem_cons] at hx\n"
             "        rcases hx with rfl | rfl | hx\n"
             "        · exact KEPT_NEW\n"
             "        · exact h2 x (by simp)\n"
             "        · exact h2 x (by simp [hx])\n"
             "      · rw [if_neg hab]\n"
             "        obtain ⟨h1, h2⟩ := ih b\n"
             "        refine ⟨by rcases h1 with h1 | h1 <;> simp [h1], fun x hx => ?_⟩\n"
             "        simp only [List.mem_cons] at hx\n"
             "        rcases hx with rfl | rfl | hx\n"
             "        · exact h2 x (by simp)\n"
             "        · exact KEPT_OLD\n"
             "        · exact h2 x (by simp [hx])\n"
             "  have hhd_ : ∀ (l : List ELT) (d R : ELT), l ≠ [] → (R = l.headD d ∨ R ∈ l) → R ∈ l := by\n"
             "    intro l d R hne h\n"
             "    rcases h with h | h\n"
             "    · cases l with\n"
             "      | nil => exact absurd rfl hne\n"
             "      | cons a t => simp [h]\n"
             "    · exact h\n")
    facts = (facts.replace("OP", op).replace("BOUND", bound).replace("KEPT_NEW", kept_new)
             .replace("KEPT_OLD", kept_old).replace("ELT", f"({rtype})"))
    key_best = re.sub(rf"\b{p}\b", best, key)
    cond = f"if {key} {op} {key_best} then {p} else {best}"
    return (f"unfold {post}; (try unfold {pre} at *); dsimp only\n  {facts}"
            f"  generalize hR_ : List.foldl (α := {rtype}) (β := {rtype}) (fun {best} {p} => {cond}) _ _ = R_\n"
            f"  obtain ⟨hmem_, hle_⟩ := hargf_ (fun ({p} : {rtype}) => {key}) _ _ _ hR_\n"
            "  have hmem2_ := hhd_ _ _ _ (by\n"
            "    first\n"
            "    | (simp only [ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range, List.range_eq_nil, "
            "not_forall]; exact ⟨1, by omega, by omega⟩)\n"
            "    | (simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega)\n"
            "    | (simp_all [List.flatMap_eq_nil_iff]; done)) hmem_\n"
            "  clear hmem_ hR_\n"
            "  simp only [List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range, forall_eq_or_imp, "
            "forall_exists_index, and_imp] at hmem2_ hle_\n"
            "  first\n"
            "  | obtain ⟨p_, ⟨j_, hj_, i_, hi_, rfl⟩, rfl⟩ := hmem2_\n"
            "  | obtain ⟨j_, hj_, i_, hi_, rfl⟩ := hmem2_\n"
            "  | obtain ⟨p_, ⟨j_, hj_, rfl⟩, rfl⟩ := hmem2_\n"
            "  | obtain ⟨j_, hj_, rfl⟩ := hmem2_\n"
            "  dsimp only at hle_ ⊢\n"
            "  obtain ⟨-, hle_⟩ := hle_\n"
            "  (repeat' apply And.intro) <;> (try intros) <;> first\n"
            "  | (simp_all; done)\n"
            "  | (exact ⟨j_, hj_, i_, hi_, by split_ifs <;> simp_all⟩)\n"
            "  | (exact ⟨j_, hj_, by split_ifs <;> simp_all⟩)\n"
            "  | (split_ifs <;> first | linarith | omega)\n"
            "  | (first | have hq_ := hle_ _ _ _ ‹_› _ ‹_› rfl rfl | have hq_ := hle_ _ _ ‹_› _ ‹_› rfl "
            "| have hq_ := hle_ _ _ ‹_› rfl rfl | have hq_ := hle_ _ ‹_› rfl\n"
            "     first\n"
            "     | (split_ifs at * <;> first | linarith | omega)\n"
            "     | (simp only [abs_eq_max_neg, max_def] at *; split_ifs at * <;> linarith))")


def _adjacent_relation(spec: str) -> str:
    """The spec's order on adjacent entries as a relation of ``p q`` (``∀ k, k < result.length - 1 → result[k]! <
    result[k + 1]!`` -> ``p < q``), or "". The clause runs to its unmatched ``)`` or to the end of the definition."""
    head = re.search(r"∀ (\w+),? \(?\1 < result\.length - 1\)? → ", spec)
    if not head:
        return ""
    k, text, depth, end = head.group(1), spec[head.end():], 0, None
    for n, ch in enumerate(text):
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth < 0:
            end = n
            break
    clause = " ".join(text[:end].split())
    rel = clause.replace(f"result[{k} + 1]!", "q").replace(f"result[{k}]!", "p")
    return "" if "result" in rel or not re.search(r"\bp\b", rel) or not re.search(r"\bq\b", rel) else rel


def _ordered_tactic(post: str, pre: str, elem: str, rel: str, result: str) -> str:
    """``rel`` pairwise over ``result`` by its construction, then the spec's parts (``_shape_tactics``)."""
    within = "(fun h => by first | omega | (simp only []; omega) | simp_all)"
    return (f"unfold {post}; (try unfold {pre} at *); (try dsimp only)\n"
            f"  have hR_ : List.Pairwise (fun (p q : {elem}) => {rel}) {result} := by\n"
            "    (try dsimp only)\n"
            "    first\n"
            "    | (rw [List.pairwise_flatMap]\n"
            "       refine ⟨fun i _ => ?_, ?_⟩\n"
            "       · first\n"
            f"         | (rw [List.pairwise_reverse, List.pairwise_map]; exact (List.pairwise_lt_range.filter _).imp {within})\n"
            f"         | (rw [List.pairwise_map]; exact (List.pairwise_lt_range.filter _).imp {within})\n"
            # reversed before the map, ``(l.filter q).reverse.map f`` (he_087's gold derivation, 2026-12-24)
            f"         | (rw [List.pairwise_map, List.pairwise_reverse]; exact (List.pairwise_lt_range.filter _).imp {within})\n"
            f"         | (rw [List.pairwise_map]; exact List.pairwise_lt_range.imp {within})\n"
            "         | (rw [List.pairwise_map, List.pairwise_filter, ← List.pairwise_reverse]\n"
            "            exact List.pairwise_lt_range.imp (fun h _ _ => by first | omega | simp_all))\n"
            "       · exact List.pairwise_lt_range.imp (fun h a ha b hb => by\n"
            "           simp only [List.mem_reverse, List.mem_map, List.mem_filter, List.mem_range] at ha hb\n"
            "           obtain ⟨_, _, rfl⟩ := ha\n"
            "           obtain ⟨_, _, rfl⟩ := hb\n"
            "           first | omega | simp_all))\n"
            f"    | exact (List.pairwise_lt_range.filter _).imp {within}\n"
            f"    | (rw [List.pairwise_map]; exact (List.pairwise_lt_range.filter _).imp {within})\n"
            "  (repeat' apply And.intro) <;> first\n"
            "  | (intro k hk\n"
            "     have h_ := List.pairwise_iff_getElem.mp hR_ k (k + 1) (by omega) (by omega) (by omega)\n"
            "     rw [getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) (by omega)]\n"
            "     exact h_)\n"
            "  | exact hR_.imp (fun {p q} h he => by subst he; first | omega | simp_all)\n"
            "  | (simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_map, List.mem_filter, "
            "decide_eq_true_eq]\n"
            "     first\n"
            "     | (intro p_ hp_; obtain ⟨_, _, _, ⟨_, _⟩, rfl⟩ := hp_; simp_all)\n"
            "     | (intros; exact ⟨_, ‹_›, _, ⟨‹_›, ‹_›⟩, rfl⟩)\n"
            "     | (intro p_ hp_; obtain ⟨_, ⟨_, _⟩, rfl⟩ := hp_; simp_all)\n"
            "     | (intro p_ hp_; obtain ⟨_, _⟩ := hp_; simp_all)\n"
            "     | grind)")


TESTING = "set_option synthInstance.maxSize 100000 in\nset_option synthInstance.maxHeartbeats 0 in\n"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
PRINT_AXIOMS = re.compile(r"depends on axioms: \[(.*?)\]", re.S)
RESOURCE_LIMIT = re.compile(r"maximum recursion depth|maximum number of heartbeats|deterministic\) timeout")


@dataclass
class Verdict:
    obligation: Obligation
    status: str                                   # PROVED | UNPROVED | ILL_FORMED | TIMEOUT
    message: str = ""
    unsolved: List[str] = field(default_factory=list)     # goal states of the parts no tactic closed
    counterexample: Optional[str] = None
    seconds: float = 0.0

    @property
    def proved(self) -> bool:
        return self.status == "PROVED"


@dataclass
class Step:
    ok: bool
    status: str                                   # applied | ill_formed | unproved | timeout | unknown_goal
    message: str = ""
    verdicts: List[Verdict] = field(default_factory=list)
    subgoals: List[Goal] = field(default_factory=list)

    def feedback(self) -> str:
        """What a person (or a model) needs to repair the step."""
        if self.ok:
            return "accepted"
        lines = [self.message] if self.message else []
        for verdict in self.verdicts:
            if verdict.proved:
                continue
            lines.append(f"- {verdict.obligation.description}: {verdict.status.lower().replace('_', ' ')}")
            lines.append(f"  to prove: {verdict.obligation.statement}")
            if verdict.message:
                lines.append(f"  Lean: {verdict.message}")
            for goal in verdict.unsolved[:2]:
                lines.append("  not closed:\n    " + goal.replace("\n", "\n    "))
            if verdict.counterexample:
                shown = verdict.counterexample
                text = shown if shown.startswith("counter-example") else f"counter-example: {shown}"
                lines.append("  " + text.replace("\n", "\n  "))
        return "\n".join(lines)


@dataclass
class Node:
    goal: Goal
    law: Optional[Law] = None
    children: List["Node"] = field(default_factory=list)
    verdicts: List[Verdict] = field(default_factory=list)


@dataclass
class Certificate:
    compiles: bool
    errors: List[str] = field(default_factory=list)
    axioms: Optional[str] = None                  # what ``#print axioms`` listed; ``None`` if it printed nothing
    tests: int = 0
    passed: int = 0
    seconds: float = 0.0

    @property
    def sound(self) -> bool:
        """It compiled and the specification theorem rests on Lean's three standard axioms only: no ``sorryAx``, no
        ``Lean.ofReduceBool`` (``native_decide``), no axiom a step might have declared."""
        if not self.compiles or self.axioms is None:
            return False
        used = {name.strip() for name in self.axioms.split(",") if name.strip()}
        return used <= STANDARD_AXIOMS

    @property
    def verified(self) -> bool:
        """A proof the kernel accepts and a program that passes every test of the task."""
        return self.sound and self.tests > 0 and self.passed == self.tests


def _if_split(law: Law) -> Optional[dict]:
    """A ``term`` whose value is ``if c then a else b`` (no hypothesis name) as the tree ``cases c`` with the terms ``a``
    and ``b``; None for any other step."""
    if getattr(law, "kind", "") != "term" or not isinstance(getattr(law, "expr", None), str):
        return None
    from FormalLLM.dsl import lean_syntax
    from FormalLLM.dsl.ast import If
    try:
        node = lean_syntax.parse(law.expr)
    except Exception:
        return None
    if not isinstance(node, If) or node.hyp:
        return None
    show = lean_syntax.show
    return {"law": "cases", "cond": show(node.cond),
            "children": [{"law": "term", "expr": show(node.then)}, {"law": "term", "expr": show(node.other)}]}


class Derivation:
    def __init__(self, task: LeanTask, lean: LeanSession, tactic: Optional[str] = None, diagnose: Optional[str] = None,
                 counterexamples: bool = True, timeout: float = 90.0, lemmas: str = LEMMAS):
        self.task, self.lean = task, lean
        self._tactic, self._diagnose = tactic, diagnose            # None: the cascade, extended by accepted helper lemmas
        # the common automation as a tactic, ``auto_close``, usable inside helper-lemma and sub-agent proofs: the model writes
        # the structure of a proof (cases, witnesses), the automation the routine parts (arithmetic, indexing, library facts)
        self.lemmas = lemmas + ("\n" + AUTO_CLOSE if lemmas is LEMMAS else "")
        self.helpers: List[HelperLemma] = []
        self.counterexamples, self.timeout = counterexamples, timeout
        self._next = 0
        root = Goal(self._fresh(), tuple((n, t) for n, t in task.params),
                    (("h_precond", f"{task.pre_name} {task.args}"),) if task.precond_arg else (), task.ret, task.root_post)
        self.nodes: Dict[int, Node] = {root.id: Node(root)}
        self.root = self.nodes[root.id]
        self._memo: Dict[str, Verdict] = {}
        self._env_id: Optional[int] = None
        self._env_restarts = -1
        self.lean_seconds = 0.0
        # where the Lean time goes, by phase (``phase``); written into every run row (``lspec_run.row_of``)
        self.timing: Dict[str, float] = defaultdict(float)
        self.counts: Dict[str, int] = defaultdict(int)
        self._phase = "cascade"
        self._libeq_tried = False
        # wall-clock seconds one step may spend on its obligations (None: no limit). The extra phases after the cascade
        # (special tactics, portfolio groups, the hammer) can each run for minutes per obligation; past the budget they are
        # skipped and the obligation is reported unproved (gpt-oss-120b, Verina advanced_42, 2026-11-16: one loop step
        # kept the prover busy for 4.5 hours)
        self.step_budget: Optional[float] = None
        self._step_deadline: Optional[float] = None

    def _out_of_time(self) -> bool:
        return self._step_deadline is not None and time.time() > self._step_deadline

    @contextmanager
    def phase(self, name: str):
        """Attribute the Lean time of the commands run inside to ``name`` (``timing``, ``counts``)."""
        old, self._phase = self._phase, name
        try:
            yield
        finally:
            self._phase = old

    def _account(self, name: str, started: float) -> None:
        self.timing[name] += time.time() - started
        self.counts[name] += 1

    def _context_hash(self) -> str:
        """What every verdict in this derivation's environment depends on besides the obligation itself (``cache.py``)."""
        text = "\x00".join([self.lemmas, self.task.compat, self.task.prelude, self._helper_text()])
        return hashlib.sha256(text.encode("utf8")).hexdigest()

    @staticmethod
    def _normalise(source: str, name: str) -> str:
        """The command with its theorem name made neutral (goal ids differ between runs for the same obligation)."""
        return re.sub(r"\b" + re.escape(name) + r"\b", "OBLIGATION", source)

    def timing_report(self) -> dict:
        return {k: {"seconds": round(v, 1), "commands": self.counts[k]}
                for k, v in sorted(self.timing.items(), key=lambda kv: -kv[1])}

    def _fresh(self) -> int:
        self._next += 1
        return self._next

    @property
    def tactic(self) -> str:
        return self._tactic or make_cascade([h.name for h in self.helpers], self._task_defs(), self.task.pre_name)[0]

    @property
    def diagnose(self) -> str:
        return self._diagnose or make_cascade([h.name for h in self.helpers], self._task_defs(), self.task.pre_name)[1]

    def _task_defs(self) -> list:
        """Names of the helper functions the task's specification defines (not its pre/postcondition)."""
        import re as _re
        names = _re.findall(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_']*)", self.task.prelude)
        skip = {self.task.pre_name, self.task.post_name, "mkArray", "empty"}          # Verina compatibility shims
        return [n for n in dict.fromkeys(names) if n not in skip][:6]

    def _helper_text(self) -> str:
        return "\n".join(h.source() for h in self.helpers)

    # --- the tree -------------------------------------------------------------------------------------------------

    def open_goals(self) -> List[Goal]:
        out, stack = [], [self.root]
        while stack:
            node = stack.pop(0)
            if node.law is None:
                out.append(node.goal)
            stack = node.children + stack if node.children else stack
        return out

    @property
    def complete(self) -> bool:
        return not self.open_goals()

    @property
    def laws_used(self) -> int:
        return sum(1 for node in self.nodes.values() if node.law is not None)

    # --- judging a step -------------------------------------------------------------------------------------------

    def _environment(self) -> int:
        """The Lean environment holding the task's definitions (loaded once; again after a restart of the session)."""
        if self._env_id is None or self._env_restarts != self.lean.restarts:
            started = time.time()
            base = self._library_env()
            self._account("library_load", started)
            started = time.time()
            source = ("" if base is not None else self.lemmas + "\n") + self.task.prelude + "\n" + self._helper_text()
            reply, env = self._load_on(source, base, self._replay_timeout())
            self._account("env_load", started)
            if env is None and reply.timed_out:
                # a starved or bloated REPL times out on a load that normally takes seconds; the session restarted itself
                # on the timeout, so try once more on the fresh process (with more time) before calling it a failure
                base = self._library_env()
                source = ("" if base is not None else self.lemmas + "\n") + self.task.prelude + "\n" + self._helper_text()
                reply, env = self._load_on(source, base, max(300.0, self.lean.command_timeout * 2))
            if env is None:
                raise ValueError("the task's own definitions do not compile: " + (reply.errors or ["?"])[0][:300])
            self._env_id, self._env_restarts = env, self.lean.restarts
        return self._env_id

    def _library_env(self) -> Optional[int]:
        """The session's environment with the lemma library elaborated once (``LeanSession.library_env``); ``None``
        for a session without it, and the library text is then sent with the task as before."""
        library_env = getattr(self.lean, "library_env", None)
        return library_env(self.lemmas) if library_env is not None else None

    def _load_on(self, source: str, base: Optional[int], timeout: Optional[float]):
        return self.lean.load(source, timeout=timeout) if base is None else self.lean.load(source, timeout=timeout,
                                                                                            env=base)

    def _replay_timeout(self) -> Optional[float]:
        """Time to re-check the helper lemmas: ``refine_portfolio`` proofs replay their closers (``grind +suggestions``,
        ``try?``...), which can take minutes each (he_001: the 90 s limit cut a proof that had just been found)."""
        n = sum(1 for h in self.helpers if "refine_portfolio" in h.proof)
        return PORTFOLIO_TIMEOUT * n if n else None

    def _run(self, source: str, timeout: Optional[float] = None):
        started = time.time()
        env = self._environment()
        started = time.time()
        reply = self.lean.run(source, timeout=timeout or self.timeout, env=env)
        self.lean_seconds += time.time() - started
        self._account(self._phase, started)
        if reply.timed_out:
            # a wall-clock timeout kills the REPL: the restart and the library/environment reload come on top (issue #1)
            self.timing["timeout_" + self._phase] += time.time() - started
            self.counts["timeout_" + self._phase] += 1
        elif getattr(self.lean, "memory_gb", lambda: 0.0)() > max(TASK_MAX_GB, getattr(self.lean, "base_gb", 0.0) + 4):
            # the REPL only grows; one command (grind, decide on a large term) can take it far past the between-task
            # recycle limit (2026-12-18: 13 GB inside Verina advanced_30, 0.6 GB left free): restart it now, the task's
            # environment is reloaded on the next command. Relative to the REPL's size with the library loaded (9.6 GB
            # on 2026-12-19): a fixed 10 GB restarted it after every command (advanced_52's replay: 42 restarts, 5.7 h)
            self.lean.restart()
            self.counts["memory_restarts"] += 1
        return reply

    def _witness_tactic(self, obligation: Obligation) -> Optional[str]:
        """An obligation about a postcondition that asks for a witness (``∃ i, ...``): the automation never chooses one,
        so try the context's number variables first (a loop very often computes exactly the index the specification
        asks for: he_012's ``∃ i, strings[i]! = s ∧ ...`` is the loop's ``b``). ``None`` when this does not apply."""
        if obligation.body is not None:
            return None
        post = self.task.post_name
        definition = self.task.prelude.split(f"def {post}", 1)
        if post not in obligation.statement or len(definition) < 2 or "∃" not in definition[1]:
            return None
        candidates = []
        depth, start = 0, None
        for k, ch in enumerate(obligation.binders):
            if ch == "(":
                if depth == 0:
                    start = k + 1
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and start is not None and ":" in obligation.binders[start:k]:
                    names, typ = obligation.binders[start:k].split(":", 1)
                    if typ.strip() in ("Nat", "ℕ", "Int", "ℤ"):
                        candidates += [n for n in names.split() if not n.startswith("h")]
        if not candidates:
            return None
        finish = ("(repeat' apply And.intro) <;> (first | omega | rfl | (simp_all; done) | "
                  "(rw [Refine.forall_mem_iff_idx]; intros; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (intros; grind))")
        tries = [f"((try unfold {post} at *); (try simp only [{post}] at *); refine ⟨{v}, ?_⟩; {finish})"
                 for v in candidates[-4:][::-1]]
        return "first | " + " | ".join(tries)

    def _shape_tactics(self, obligation: Obligation) -> List[str]:
        """Tactics for shapes the common cascade handles badly, each tried as a command of its own (a proof found becomes a
        helper lemma, as for the other specials). They start by unfolding only the pre/postcondition: the cascade's
        ``dsimp``/``simp_all`` first unfolds ``String.mk``, ``Nat.toDigits`` and the task's functions too, and on closed
        forms that ran out of heartbeats before any library lemma was tried (he_038, he_044, he_079, he_087)."""
        if obligation.body is not None:
            return []
        post, pre = self.task.post_name, self.task.pre_name
        start = (f"(try unfold {post} {pre} at *); (try simp only [{post}] at *); "
                 "(try simp only [Refine.string_toList_mk, Refine.string_length_mk] at *); ")
        tactics = []
        # a loop step over a prefix, or a value named as a list's minimum/maximum (``PREFIX_STEP``, issue #2): quick
        # (seconds), so it goes first. Gated on a prefix step or a hypothesis naming the minimum/maximum: a closed form
        # with ``max?`` only in the goal (advanced_30's brute force) is not this shape, and it cost ~25 s per failure
        # a program that calls one of the library's efficient algorithms (``EFFICIENT_SPECS``): first, quick
        tactics += efficient_tactics(obligation.statement, post, pre, self.task.prelude)
        tactics += closed_form_tactics(obligation.statement, post, pre, self.task.prelude)
        tactics += number_tactics(obligation.statement, post, pre, self.task.prelude, obligation.binders)
        both = obligation.binders + " " + obligation.statement
        # the exit of a loop that filters a prefix (``acc.toList = (l.take i).filter p``, ``¬ i < ...``): the whole list
        # filtered; membership, counts and order of what the filter keeps (verina_basic_34). And the exit of a scan
        # "ok iff every element so far equals the first" (``Refine.allsame_exit``, verina_basic_38). Both had passed
        # strict gold only through ``exact?``/``grind +suggestions`` search, which a larger library made time out
        # (regression found 2026-12-24); quick (under a second), so they go first
        if obligation.statement.startswith(post) and "¬" in obligation.binders:
            if re.search(r"\.take \w+\)\.filter ", obligation.binders):
                tactics.append(f"(try unfold {post} {pre} at *); (try casesm* _ ∧ _); "
                               "(try rw [List.take_of_length_le (by simp; omega)] at *); "
                               "(try simp only [← Array.all_toList, List.all_eq_true, decide_eq_true_eq, List.mem_filter, *]); "
                               "(repeat' apply And.intro) <;> (try intros) <;> (try casesm* _ ∧ _) <;> "
                               "first | (exact Refine.idxOf_filter_le _ _ _ _ ‹_› ‹_›) | "
                               "grind [List.count_filter, Refine.idxOf_filter_le]")
            if re.search(r"↔ \(∀ \w+, \(\w+ < \w+\) → \([^()]*\[\w+\]! = [^()]*\[0\]!\)\)", obligation.binders):
                tactics.append(f"(try unfold {post} {pre} at *); (try casesm* _ ∧ _); "
                               "exact Refine.allsame_exit _ _ _ ‹_› ‹_› ‹_›")
            # the two-sum search's outer exit (``Refine.ts_outer_exit``; the precondition says some pair sums to the
            # target, ``¬ List.Pairwise (fun a b => a + b ≠ target)``; Verina basic_102, was task-specific)
            hyps = re.findall(r"\((h\d+[ig]) : ", obligation.binders)
            inv = [h for h in hyps if h.endswith("i")]
            grd = [h for h in hyps if h.endswith("g")]
            if inv and grd and "List.Pairwise (fun a b => a + b ≠" in (self.task.prelude or ""):
                tactics.append(f"(try unfold {post} at *)\n  "
                               f"exact Refine.ts_outer_exit _ _ (by unfold {pre} at h_precond; "
                               "first | exact h_precond.2 | exact h_precond) "
                               f"_ _ _ _ {inv[-1]} {grd[-1]}")
        # a halving loop step (``k % 2 = 1`` or ``= 0`` known, ``k / 2`` in the next state; classic fast_power): k written
        # as 2q + 1 or 2q, the invariant's equation then by ``linear_combination``/``ring``; the variant by omega
        # (the else branch states the parity negated: ``¬ ((k % 2) = 1)``)
        par = re.search(r"(¬ )?\(\((\w+) % 2\) = ([01])\)\)", obligation.binders)
        invs = re.findall(r"\((h\d+i) : ", obligation.binders)
        if par and invs and f"{par.group(2)} / 2" in obligation.statement:
            k_, odd = par.group(2), (par.group(3) == "1") != bool(par.group(1))
            form = "2 * q + 1" if odd else "2 * q"
            tactics.append("(try dsimp only)\n  refine ⟨?_, by omega⟩\n  "
                           f"obtain ⟨_q, _hq⟩ : ∃ q, {k_} = {form} := ⟨{k_} / 2, by omega⟩\n  subst _hq\n  "
                           f"rw [show ({form.replace('q', '_q')}) / 2 = _q by omega]\n  "
                           f"first | linear_combination {invs[-1]} | (rw [← {invs[-1]}]; ring) | (simp_all [pow_succ, pow_mul]; ring)")
        # the variant ``⌊A / d⌋₊ + 1 - k`` decreases on ``k + 1`` (classic sqrt_approx: the guard ``X * X ≤ N`` with
        # ``X = (k + 1) * e``): ``k + 1 ≤ ⌊A / d⌋₊`` by ``Nat.le_floor``, clearing d, and ``(X - 1/2)^2 ≥ 0``
        fl = re.search(r"\(⌊([^⌊⌋]+) / (\w+)⌋₊ \+ 1\) - (\w+)\)$", obligation.statement)
        sq = re.search(r"\((\(.+?\)) \* \1\) ≤ ", obligation.binders)
        if fl and sq:
            a_, d_, k_ = fl.groups()
            tactics.append(f"(try unfold {pre} at h_precond); (try casesm* _ ∧ _)\n  (try dsimp only)\n  "
                           "refine ⟨by push_cast; first | assumption | linarith, ?_⟩\n  "
                           f"have _hfl : {k_} + 1 ≤ ⌊{a_} / {d_}⌋₊ := Nat.le_floor (by\n    push_cast\n    "
                           f"rw [le_div_iff₀ (by assumption)]\n    nlinarith [sq_nonneg ({sq.group(1)} - 1 / 2)])\n  omega")
        # a closed form with binary digits ``Nat.toDigits 2 x`` (he_079 wraps them in "db"…"db"): the library's facts
        # about them (only 0/1, value x, "0" for 0, leading '1'), then the digit list abstracted, so simp works on the
        # surrounding take/drop/append instead of unfolding ``Nat.toDigits`` (he_079 had grown to 970 s, then failed
        # strict gold on 2026-12-24; this closes it in under a second)
        bins = list(dict.fromkeys(re.findall(r"Nat\.toDigits 2 ([\w.]+|\([^()]*\))", obligation.statement)))
        if bins and len(bins) <= 2:
            facts = "".join(f"have _bd{j}a := Refine.toDigits2_all01 {x}; have _bd{j}b := Refine.foldl_toDigits2 {x}; "
                            f"have _bd{j}c := Refine.toDigits2_zero {x}; have _bd{j}d := Refine.toDigits2_head {x}; "
                            f"have _bd{j}e := Refine.toDigits_length_pos 2 {x}; "
                            f"generalize Nat.toDigits 2 {x} = _bl{j} at *; " for j, x in enumerate(bins))
            plain = [f for f in self._task_defs() if f not in self._recursive_defs()]
            extra = "".join(f", {f}" for f in plain)
            tactics.append(f"(try unfold {post} {pre} at *); (try simp only [Refine.string_toList_mk]); " + facts +
                           f"simp [List.drop_append, List.take_append{extra}] <;> (try omega) <;> (try simp_all) <;> "
                           "(try omega)")
        if (re.search(r"\.take \(\w+ \+ 1\)", both) or ".min?.get!" in obligation.binders
                or ".max?.get!" in obligation.binders):
            tactics.append(start + PREFIX_STEP)
        # issue #9 (HumanEval): rounding half away from zero (``round_half_away``, he_099); a square root rounded to
        # hundredths through ``Nat.sqrt ⌊40000 * A⌋₊`` (``round_sqrt_hundredths``, he_071: 0 ≤ A from the task's own
        # definitions and the hypotheses); a prime divisor of n ≠ 1 as a witness (he_059: "no prime factor above q" on
        # the loop exit, with q = 1, contradicts it)
        both_text = obligation.binders + " " + obligation.statement
        if re.search(r"⌊[^⌋]*\+ \(?1 / 2\)?⌋", obligation.statement):
            tactics.append(f"(try unfold {post} at *); (try dsimp only); exact Refine.round_half_away _")
        # (either order of the product, ``⌊40000 * A⌋₊`` or ``⌊A * 40000⌋₊``: ``round_sqrt_hundredths_r``)
        if "Nat.sqrt ⌊40000 *" in obligation.statement or re.search(r"Nat\.sqrt ⌊[^⌋]* \* 40000⌋₊", obligation.statement):
            defs = [f for f in self._task_defs() if f not in self._recursive_defs()]
            unfold_defs = f"(try unfold {' '.join(defs)}); " if defs else ""
            # the lemma for the order written: trying the other one first makes Lean unfold the rationals (timeout)
            rsh = "round_sqrt_hundredths" if "Nat.sqrt ⌊40000 *" in obligation.statement else "round_sqrt_hundredths_r"
            tactics.append(f"(try unfold {post} at *); (try unfold {pre} at *); (repeat' apply And.intro) <;> intro _h <;> "
                           f"first | exact absurd _h ‹_› | (refine Refine.{rsh} _ ?_; " + unfold_defs +
                           "(try dsimp only); (try push_neg at *); (try casesm* _ ∧ _); (try simp only [div_eq_mul_inv]); "
                           "(repeat' apply mul_nonneg) <;> "
                           "first | linarith | positivity)")
        # the same rounding written with an ``if`` (GPT-5.4, he_071, 2026-12-21): ``m = Nat.sqrt ⌊A * 10000⌋₊``, then
        # ``m / 100`` or ``(m + 1) / 100`` (``round_sqrt_hundredths_if``); as the property of a bound value or inside the
        # postcondition
        if "Nat.sqrt" in obligation.statement and "⌊" in obligation.statement and "if " in obligation.statement:
            defs = [f for f in self._task_defs() if f not in self._recursive_defs()]
            unfold_defs = f"(try unfold {' '.join(defs)}); " if defs else ""
            nonneg = (unfold_defs + f"(try dsimp only); (try unfold {pre} at *); (try push_neg at *); (try casesm* _ ∧ _); "
                      "(try simp only [div_eq_mul_inv]); (repeat' apply mul_nonneg) <;> first | linarith | positivity")
            rshi = "round_sqrt_hundredths_if_l" if "⌊10000 *" in obligation.statement else "round_sqrt_hundredths_if"
            # the value equals the lemma's up to casts and arithmetic: `↑(m + 1)` for `↑m + 1`, `m / 100 + 1 / 100` for
            # `(m + 1) / 100` (GPT-5.4's spellings, 2026-12-23)
            hr = ("(by first | rfl | (push_cast; rfl) | (simp only [Nat.cast_add, Nat.cast_one]; done) | "
                  "(simp only [Nat.cast_add, Nat.cast_one]; ring_nf))")
            tactics.append(f"(try dsimp only)\n  refine Refine.{rshi} _ ?_ _ {hr}\n  " + nonneg)
            tactics.append(f"(try unfold {post} at *); (try unfold {pre} at *); (repeat' apply And.intro) <;> intro _h <;> "
                           f"first | exact absurd _h ‹_› | ((try dsimp only); refine Refine.{rshi} _ ?_ _ {hr}; "
                           + nonneg + ")")
        # one trial-division step when ``d ∣ rem`` (``trial_div_step``, he_025, GPT-5.4): ``(d, rem / d, fs ++ [d])`` keeps
        # "product times remainder is n, factors prime, sorted, at most d, no k in [2, d) divides rem"
        td = re.search(r"\(\((\w+), \((\w+) / \1, (\w+) \+\+ \[\1\]\)\)\)", obligation.statement)
        if td:
            d_, r_, f_ = td.groups()
            nn = re.search(rf"\({re.escape(f_)}\.prod \* {re.escape(r_)}\) = (\w+)\)", obligation.binders)
            if nn:
                hs_ = re.findall(r"\((\w+) : \(\([^\n]*? ∧ ", obligation.binders)
                proj = "first | assumption" + "".join(f" | exact {h}{'.2' * k}{e}" for h in hs_ for k in range(9) for e in (".1", ""))
                tactics.append(f"obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step {nn.group(1)} {d_} {r_} {f_} "
                               + " ".join(f"(by {proj})" for _ in range(6)) + " (by assumption) (by assumption)\n"
                               "  (try dsimp only)\n  (repeat' apply And.intro) <;> first | exact _t1 | exact _t2 | exact _t3 | "
                               "exact _t4 | exact _t5 | exact _t6 | exact _t7 | exact _t8 | exact _t9 | omega | assumption")
        # the other trial-division step, ``¬ d ∣ rem`` (``trial_div_skip``, he_025): ``(d + 1, rem, fs)``
        tk = re.search(r"\(\(\((\w+) \+ 1, \((\w+), (\w+)\)\)\)\)", obligation.statement)
        if tk and re.search(rf"¬ \({re.escape(tk.group(1))} ∣ {re.escape(tk.group(2))}\)", obligation.binders):
            d_, r_, f_ = tk.groups()
            hs_ = re.findall(r"\((\w+) : \(\([^\n]*? ∧ ", obligation.binders)
            proj = "first | assumption" + "".join(f" | exact {h}{'.2' * k}{e}" for h in hs_ for k in range(9) for e in (".1", ""))
            tactics.append(f"obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip {d_} {r_} {f_} "
                           + " ".join(f"(by {proj})" for _ in range(3)) + " (by assumption) (by assumption)\n"
                           "  (try dsimp only)\n  (repeat' apply And.intro) <;> first | exact _s1 | exact _s2 | exact _s3 | "
                           f"exact _s4 | exact _s5 | ({proj}) | omega")
        # trial division, any of the invariants GPT-5.4 wrote for he_025 (2026-12-21): the hypotheses are first put in one
        # form (conjunctions split, also under `∀ p ∈ fs`; `m % k = 0` read as `k ∣ m`; `a ∧ b → c` curried; `¬ a ≤ b`
        # as `b < a`), then the loop's exit (`if m = 1 then fs else fs ++ [m]`: m is 1 or a prime at least d), the
        # step `(d, m / d, fs ++ [d])` and the skip `(d + 1, m, fs)` follow from the library's facts
        _tn = ("(try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, "
               "← Nat.dvd_iff_mod_eq_zero] at *)\n  (try casesm* _ ∧ _)")
        _tnf = "and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt"
        _td = re.search(r"∀ (\w+), \(*(?:2 ≤ \1\)* (?:∧|→) \(*\1 < (\w+)|\1 < (\w+)\)* (?:∧|→) \(*2 ≤ \1)\)",
                        obligation.binders)
        _tx = (re.search(r"if (\w+) = 1 then (\w+) else \2 \+\+ \[\1\]", obligation.statement)
               or re.search(r"(\w+) \+\+ \(if (\w+) = 1 then \[\] else \[\2\]\)", obligation.statement))
        if _td and _tx:
            m_, f_ = (_tx.group(1), _tx.group(2)) if _tx.re.pattern.startswith("if") else (_tx.group(2), _tx.group(1))
            d_ = _td.group(2) or _td.group(3)
            nn = re.search(rf"\(?{re.escape(f_)}\.prod \* {re.escape(m_)}\)? = (\w+)\)", obligation.binders)
            if nn:
                n_ = nn.group(1)
                tactics.append(
                    f"(try unfold {post} at *); (try unfold {pre} at *); (try dsimp only)\n  {_tn}\n"
                    f"  have _m1 : 1 ≤ {m_} := Refine.prod_mul_pos {f_} {m_} {n_} (by assumption) (by first | assumption | omega)\n"
                    "  split_ifs with _hm1\n"
                    "  · subst _hm1; simp only [mul_one, List.append_nil] at *; exact ⟨by assumption, by assumption, by assumption⟩\n"
                    f"  · have _hd : {d_} ≤ {m_} := Refine.trial_no_div_ge {d_} {m_} (by omega) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < {d_} → 2 ≤ x → ¬x ∣ {m_}› _x _h2 _h1))\n"
                    f"    have _hp : Nat.Prime {m_} := by\n"
                    "      first\n"
                    f"        | exact (Refine.trial_no_div_prime {d_} {m_} _m1 (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < {d_} → 2 ≤ x → ¬x ∣ {m_}› _x _h2 _h1)) (by assumption)).resolve_left _hm1\n"
                    f"        | (exfalso; have := ‹¬{m_} = 1 → {m_} < {d_}› _hm1; omega)\n"
                    "        | (exfalso; omega)\n"
                    f"    exact Refine.factor_append {n_} {m_} {f_} (by assumption) (by assumption) (by assumption) _hp\n"
                    f"      (by first | assumption | exact ‹¬{m_} = 1 → ∀ p ∈ {f_}, p ≤ {m_}› _hm1 | "
                    f"(intro p hp; exact ‹∀ p ∈ {f_}, ¬{m_} = 1 → p ≤ {m_}› p hp _hm1) | "
                    f"(intro p hp; have := ‹∀ p ∈ {f_}, p ≤ {d_}› p hp; omega) | "
                    f"(exfalso; have := ‹¬{m_} = 1 → {m_} < {d_}› _hm1; omega))")
        if td:
            d_, r_, f_ = td.groups()
            nn = re.search(rf"\(?{re.escape(f_)}\.prod \* {re.escape(r_)}\)? = (\w+)\)", obligation.binders)
            if nn:
                tactics.append(
                    f"(try unfold {pre} at *)\n  (try dsimp only)\n  {_tn}\n"
                    f"  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step {nn.group(1)} {d_} {r_} {f_} "
                    + " ".join("(by assumption)" for _ in range(5)) + f" (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < {d_} → 2 ≤ x → ¬x ∣ {r_}› _x _h2 _h1)) (by assumption) (by assumption)\n"
                    f"  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux {d_} {r_} (by assumption) (by assumption)\n"
                    f"  (try simp only [{_tnf}] at _t1 _t2 _t3 _t4 _t5 _t6 _t7 _t8 _t9)\n  (try casesm* _ ∧ _)\n"
                    "  (repeat' apply And.intro) <;> first | assumption | omega | (apply _t6; omega)")
        if tk and re.search(rf"¬ \(\(?{re.escape(tk.group(2))} % {re.escape(tk.group(1))}\)? = 0\)|"
                            rf"\({re.escape(tk.group(2))} % {re.escape(tk.group(1))}\)? ≠ 0|"
                            rf"¬ \({re.escape(tk.group(1))} ∣ {re.escape(tk.group(2))}\)", obligation.binders):
            d_, r_, f_ = tk.groups()
            tactics.append(
                f"(try unfold {pre} at *)\n  (try dsimp only)\n  {_tn}\n"
                f"  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip {d_} {r_} {f_} (by assumption) (by assumption) "
                f"(by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < {d_} → 2 ≤ x → ¬x ∣ {r_}› _x _h2 _h1)) (by assumption) (by assumption)\n"
                f"  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux {d_} {r_} (by assumption) (by assumption)\n"
                f"  (try simp only [{_tnf}] at _s1 _s2 _s3 _s4 _s5)\n  (try casesm* _ ∧ _)\n"
                "  (repeat' apply And.intro) <;> first | assumption | omega")
        # separating balanced groups with the groups kept as strings and an open group (GPT-5.4's invariant for he_001,
        # 2026-12-21): the next element closes the group (`groups ++ [String.mk (cur ++ [x])]`, `[]`) or joins it; the
        # step as one term with `if`s or after a `cases` on "balanced"
        if "String.mk" in obligation.statement and ".flatten" in obligation.statement and "String.toList" in obligation.binders:
            bal = f"(by first | exact h_precond.1 | assumption | (unfold {pre} at h_precond; exact h_precond.1))"
            tactics.append("(try dsimp only)\n  (try split_ifs with _hb)\n  all_goals first\n"
                           f"    | exact Refine.groups_str_close _ _ _ _ _ _ {bal} (by assumption) (by assumption) (by assumption)\n"
                           f"    | exact Refine.groups_str_open _ _ _ _ _ _ {bal} (by assumption) (by assumption) (by assumption)")
        # issue #10: a postcondition about the legacy ``String.splitOn " "`` of a value built by joining words with " "
        # (he_015, he_019, he_086): ``splitOn_intercalate_space`` reads the split of a join back as the words (no word
        # holds a space; the list is nonempty), ``splitOn_intercalate_guard`` the same under ``if r = "" then [] else``
        # (no word is empty); the side conditions come from the splitOn facts (pieces hold no space, numerals neither),
        # and a list sorted by mergeSort on a key is adjacent-ordered (``mergeSort_key_adj``)
        if "splitOn" in both_text or "splitOn" in self.task.prelude.split(f"def {post}", 1)[-1][:600]:
            _ns = "exact Refine.splitOn_space_no_space _ | exact Refine.nospace_mergeSort_guard _ _ | (intro _w _hw; obtain ⟨_a, _ha, rfl⟩ := List.mem_map.mp _hw; first | exact Refine.space_not_mem_toString _a | (simp only [Refine.string_mk_eq_ofList, String.toList_ofList, List.mem_mergeSort]; exact Refine.splitOn_space_no_space _ _a _ha))"
            _ne = "(simp; done) | exact Refine.splitOn_space_ne_nil _ | simpa using Refine.splitOn_space_ne_nil _"
            tactics.append(start + "(try dsimp only at *); rw [Refine.splitOn_intercalate_space] <;> first | " + _ns
                           + " | " + _ne + " | (refine ⟨by simp, fun _i _hi => ?_⟩; rw [Refine.getElem_bang_map_of_lt _ _ _i _hi]; simp only [Refine.string_mk_eq_ofList, String.toList_ofList, String.length_ofList]; exact ⟨List.isPerm_iff.mpr (List.mergeSort_perm _ _), Refine.mergeSort_key_adj _ _⟩)")
            tactics.append(start + "(try dsimp only at *); rw [Refine.splitOn_intercalate_guard] <;> first | exact ⟨List.isPerm_iff.mpr (List.mergeSort_perm _ _), Refine.mergeSort_key_adj _ _⟩ | "
                           + _ns + " | exact Refine.nonempty_words_guard _ _ _ h_precond (by decide)")
        if "Nat.Prime" in both_text or "Nat.Prime" in self.task.prelude.split(f"def {post}", 1)[-1][:600]:
            for v, typ in _binder_types(obligation.binders):
                if typ.strip() == "Nat" and re.search(r"∣ \(?" + re.escape(v) + r"\b", both_text):
                    tactics.append(start + "(try intros); (try casesm* _ ∧ _); "
                                   f"obtain ⟨_p, _hp, _hpn⟩ := Nat.exists_prime_and_dvd (show {v} ≠ 1 by omega); "
                                   "have := _hp.two_le; have := Nat.le_of_dvd (by omega) _hpn; "
                                   "grind [Nat.dvd_iff_mod_eq_zero]")
                    break
        # n as the product of its prime powers ``p ^ padicValNat p n`` when the task's own divide-out function ``f n p``
        # (divide by p while p ∣ n), folded over distinct primes, leaves 1 (``divide_out_fold``; its two equations proved
        # for f by unfolding it; Verina advanced_10, issue #8)
        if "padicValNat" in obligation.statement or ".factorization" in obligation.statement:
            # ``n.factorization p`` is ``padicValNat p n`` for a prime p (``map_factorization_eq_padic``; GPT-5.4's
            # ``primes.map(lambda p: (p, n.factorization p))``, 2026-12-19)
            prime_of = ("(fun p hp => by first | exact of_decide_eq_true (List.all_eq_true.mp ‹_› p hp) | "
                        "simpa using List.all_eq_true.mp ‹_› p hp)")
            to_padic = (f"(try rw [Refine.map_factorization_eq_padic _ {prime_of} _]); "
                        if ".factorization" in obligation.statement else "")
            heads = re.finditer(r"(?m)^def\s+([A-Za-z_][\w']*)\s*\((\w+)\s*:\s*Nat\)\s*\((\w+)\s*:\s*Nat\)\s*:\s*Nat",
                                self.task.prelude)
            for m in heads:
                f = m.group(1)
                if f not in self._recursive_defs():
                    continue
                plain = [g for g in self._task_defs() if g not in self._recursive_defs()]
                unfold_plain = f"(try unfold {' '.join(plain)} at *); " if plain else ""
                tactics.append(f"(try unfold {post} {pre} at *); {unfold_plain}(try casesm* _ ∧ _); {to_padic}"
                               f"have hdo1 : ∀ n p, p > 1 → n > 0 → n % p = 0 → {f} n p = {f} (n / p) p := by "
                               f"intro n p a b c; rw [{f}]; simp [a, b, c]\n  "
                               f"have hdo2 : ∀ n p, p > 1 → n > 0 → ¬ n % p = 0 → {f} n p = n := by "
                               f"intro n p a b c; rw [{f}]; simp [a, b, c]\n  "
                               f"have hmain := Refine.divide_out_fold {f} hdo1 hdo2\n  "
                               "refine ⟨hmain _ _ (by assumption) (fun p hp => by first | exact of_decide_eq_true "
                               "(List.all_eq_true.mp ‹_› p hp) | simpa using List.all_eq_true.mp ‹_› p hp) (by assumption) "
                               "(by assumption), ?_, ?_⟩ <;> simp_all")
                break
        # one step of a divide-out loop (``x % p = 0`` in the hypotheses, ``x / p`` in the goal) over the task's own
        # recursive divide-out function ``f n p``: p > 1 (a member of a list of primes), x = p * q, x / p = q, and
        # f (p * q) p = f q p from f's defining equation (issue #8, GPT-5.4's advanced_10 inner-loop step)
        def _quotient_names(x, p):    # binders ``(h : y = x / p)`` naming the quotient
            return [h for h in re.findall(r"\((\w+) : \w+ = " + re.escape(f"{x} / {p}") + r"\)", obligation.binders)]
        step = next((m for m in re.finditer(r"\((\w+) : \(*(\w+) % ([^()=]+?)\)? = 0\)", obligation.binders)
                     if f"{m.group(2)} / {m.group(3)}" in obligation.statement
                     or _quotient_names(m.group(2), m.group(3))), None)
        if step is not None:
            hyp, x, p = step.groups()
            substs = "".join(f"subst {h}; " for h in _quotient_names(x, p))
            # p = L[k]! with every member of L prime (the precondition): name L, as ``‹∀ _ ∈ _, Nat.Prime _›`` unifies
            # the wrong way round; no ``simp_all`` (on advanced_10's invariant it hit maxRecDepth, which ``try`` cannot catch)
            lk = re.fullmatch(r"(\w+)\[(\w+)\]!", p)
            member_prime = (f" | exact ‹∀ x ∈ {lk.group(1)}, Nat.Prime x› _ "
                            f"(Refine.getElem_bang_mem {lk.group(1)} {lk.group(2)} (by omega))") if lk else ""
            heads = re.finditer(r"(?m)^def\s+([A-Za-z_][\w']*)\s*\((\w+)\s*:\s*Nat\)\s*\((\w+)\s*:\s*Nat\)\s*:\s*Nat",
                                self.task.prelude)
            for m in heads:
                f = m.group(1)
                if f not in self._recursive_defs():
                    continue
                tactics.append(
                    f"{substs}(try unfold {post} at *); (try unfold {pre} at h_precond); "
                    "(try simp only [List.all_eq_true, decide_eq_true_eq] at h_precond); (try intros); "
                    "(try casesm* _ ∧ _)\n  "
                    f"have hdo1 : ∀ n p, p > 1 → n > 0 → n % p = 0 → {f} n p = {f} (n / p) p := by "
                    f"intro n p a b c; rw [{f}]; simp [a, b, c]\n  "
                    f"have _hp1 : 1 < {p} := by first | assumption | omega | exact Nat.Prime.one_lt (by first | "
                    f"assumption{member_prime})\n  "
                    f"generalize {p} = _p at *\n  "
                    f"obtain ⟨_q, rfl⟩ := Nat.dvd_of_mod_eq_zero {hyp}\n  "
                    "rcases Nat.eq_zero_or_pos _q with _hq0 | _hq0\n  "
                    "· subst_vars; simp_all\n  "
                    "have _e := hdo1 (_p * _q) _p _hp1 (Nat.mul_pos (by omega) _hq0) (by simp)\n  "
                    "simp only [Nat.mul_div_cancel_left _q (show 0 < _p by omega)] at *\n  "
                    "(repeat' apply And.intro) <;> first | omega | (subst_vars; ring1) | "
                    f"(rw [← _e]; convert ‹{f} (_p * _q) _p = _› using 2 <;> ring1) | "
                    f"(rw [← _e]; convert (‹_ = {f} (_p * _q) _p›).symm using 2 <;> ring1) | "
                    "(have := Nat.mul_le_mul_right _q (show 2 ≤ _p by omega); omega) | grind")
                break
            else:
                # trial division with no divide-out function (he_025: n2 % d = 0 under "no factor of n2 in [2, d)"):
                # d is prime (its least factor above 1), n2 = d * q, factors of q divide n2, and q = 1 or q ≥ d
                if re.fullmatch(r"\w+", p):
                    tactics.append(
                        f"{substs}(try unfold {post} at *); (try unfold {pre} at *); (try intros); (try dsimp only at *); "
                        "(try casesm* _ ∧ _)\n  "
                        f"have _hd := Nat.dvd_of_mod_eq_zero {hyp}\n  "
                        f"have _hdn : {p} ≤ {x} := Nat.le_of_dvd (by omega) _hd\n  "
                        f"try have _hp : Nat.Prime {p} := Refine.prime_of_least_divisor _ _ (by omega) _hd ‹_›\n  "
                        "obtain ⟨_q, rfl⟩ := _hd\n  "
                        "have _hq0 : 0 < _q := Nat.pos_of_ne_zero (by rintro rfl; simp at *)\n  "
                        f"simp only [Nat.mul_div_cancel_left _q (show 0 < {p} by omega)] at *\n  "
                        f"have _hdq : ∀ k, k ∣ _q → k ∣ {p} * _q := fun k h => Dvd.dvd.mul_left h {p}\n  "
                        "(repeat' apply And.intro) <;> (try intros) <;> first | omega | "
                        "(exact (Nat.lt_or_ge _q 2).elim (fun _h => Or.inl (by omega)) (fun _h => Or.inr "
                        "(Refine.ge_of_no_small_factor _ _ _h fun k a b c => "
                        f"‹∀ k, 2 ≤ k → k < {p} → ¬ k ∣ {p} * _q› k a b (_hdq k c)))) | "
                        f"(have := Nat.mul_le_mul_right _q (show 2 ≤ {p} by omega); omega) | "
                        "grind [Refine.ge_of_no_small_factor, List.prod_append, Refine.getElem_bang_append_lt, "
                        "Refine.getElem_bang_append_length, Refine.getElem_bang_mem]")
        # the first index where a property holds, found with ``find?`` on ``List.range (N + 1)`` (``.getD d``): it holds
        # there and at no smaller index (``find_range_first``, added by the ``find_range_facts`` tactic; it exists because
        # it holds at N, from the precondition; Verina advanced_52, GPT-5.4's ``range(len(nums) + 1).find?(...)``)
        if "find?" in both_text and "List.range" in both_text and "getD" in both_text:
            tactics.append(
                "(try subst_vars); find_range_facts\n  "
                f"obtain ⟨hf1, hf2, hf3⟩ := hfind ⟨_, Nat.lt_succ_self _, by simp_all [{pre}, List.take_of_length_le]⟩\n  "
                "generalize ((List.range _).find? _).getD _ = _m at *\n  "
                f"(try unfold {post} at *); (try dsimp only)\n  "
                "(repeat' apply And.intro) <;> (try split) <;> first | exact hf1 | simpa using hf2 _ (by omega) | "
                "((obtain rfl : _m = 0 := by omega); simp_all; first | omega | (have := ‹∀ x, _ ≤ x› 0; omega)) | "
                "simp_all | grind")
        # a brute-force search over index pairs (``flatMap`` over ``List.range``) for two positions whose entries sum to a
        # target, taking the first hit (``find?`` ... ``getD`` or ``headD``): the precondition gives one such pair i < j
        # (from a count of pairwise sums, an ``any``, or directly); in the "nothing found" case that pair is in the
        # searched list (contradiction), otherwise the hit is a member of the list, so its indices are in range and its
        # entries sum to the target (GPT-5.4, Verina advanced_78 / advanced_80, 2026-12-19)
        pair_sum = re.search(r"\(?(\w+)\[[^\[\]]+\]! \+ \1\[[^\[\]]+\]!\)? (?:==|=) (\w+)", obligation.statement)
        if (pair_sum and "flatMap" in obligation.statement and "List.range" in obligation.statement
                and ("find?" in obligation.statement or "headD" in obligation.statement) and "h_precond" in obligation.binders):
            arr, tgt = pair_sum.groups()
            size = f"{arr}.size" if re.search(rf"\({re.escape(arr)} : Array\b", obligation.binders) else f"{arr}.length"
            mems = ("List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', "
                    "Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq")
            witness = (f"first | exact {{h}} (_i, _j) (by simp only [{mems}]; grind) "
                       f"| exact {{h}} (_j, _i) (by simp only [{mems}]; grind)")
            hit = ("(try casesm* _ ∧ _)\n    (repeat' apply And.intro) <;> first | omega | linarith | (simp; omega) "
                   "| (simp -discharger; linarith) | simpa using _hp | (simp_all; omega) "
                   "| (simp_all; simp only [← getElem!_pos] at *; linarith) | (simp_all; linarith) | simp_all "
                   "| grind [add_comm, getElem!_pos]")
            tactics.append(
                f"have _pair : ∃ i j, i < j ∧ j < {size} ∧ {arr}[i]! + {arr}[j]! = {tgt} := by\n    "
                f"(try unfold {pre} at h_precond); (try dsimp only at h_precond)\n    "
                "first\n    "
                "| (obtain ⟨_, _hc⟩ := h_precond; have _hpos := Nat.lt_of_lt_of_eq Nat.zero_lt_one _hc.symm\n       "
                "rw [List.count_pos_iff] at _hpos\n       "
                f"simp only [{mems}] at _hpos; first | grind | grind [add_comm] | aesop)\n    "
                f"| (obtain ⟨_, _ha, _⟩ := h_precond; simp only [List.any_eq_true, {mems}] at _ha\n       "
                "first | (obtain ⟨_x, _hx, _y, _hy, _hs⟩ := _ha; first | exact ⟨_y, _x, by omega, by omega, by linarith⟩ "
                "| exact ⟨_x, _y, by omega, by omega, by linarith⟩) | grind [add_comm] | aesop)\n    "
                "| (simp_all [List.any_eq_true]; first | grind [add_comm] | aesop)\n  "
                "obtain ⟨_i, _j, _hij, _hj, _hs⟩ := _pair\n  "
                f"(try unfold {post} at *); (try dsimp only at ⊢)\n  "
                + ("generalize _hq : List.find? _ _ = _o at *\n  "
                   "cases _o with\n  "
                   "| none =>\n    "
                   "exfalso\n    "
                   "rw [List.find?_eq_none] at _hq\n    "
                   "first\n    "
                   f"| exact absurd (by first | simpa using _hs | (simp only [beq_iff_eq, decide_eq_true_eq]; grind)) (_hq (_i, _j) (by simp only [{mems}]; grind))\n    "
                   f"| exact absurd (by first | simpa using _hs | (simp only [beq_iff_eq, decide_eq_true_eq]; grind)) (_hq (_j, _i) (by simp only [{mems}]; grind))\n  "
                   "| some _q =>\n    "
                   "have _hm := List.mem_of_find?_eq_some _hq\n    "
                   "have _hp := List.find?_some _hq\n    "
                   "simp only [Option.getD_some] at *\n    "
                   f"simp only [{mems}, Prod.ext_iff] at _hm\n    "
                   "simp only [beq_iff_eq, decide_eq_true_eq] at _hp\n    " + hit
                   if "find?" in obligation.statement else
                   "generalize _hL : List.flatMap _ _ = _L\n  "
                   "cases _L with\n  "
                   "| nil =>\n    "
                   "exfalso\n    "
                   "rw [List.eq_nil_iff_forall_not_mem] at _hL\n    "
                   + witness.format(h="_hL") + "\n  "
                   "| cons _q _t =>\n    "
                   "have _hm := List.mem_cons_self (a := _q) (l := _t)\n    "
                   "rw [← _hL] at _hm\n    "
                   f"simp only [{mems}, Prod.ext_iff] at _hm\n    "
                   "have _hp := True.intro\n    "
                   "simp only [List.headD_cons]\n    " + hit))
        # the lexicographically first pair (i, j), i < j, with A[i] + A[j] = T, found by two nested searches over
        # ``List.range`` (the first i with a partner, then its first partner), when the precondition says some pair exists
        # (``¬ List.Pairwise (· + · ≠ T)``) and the postcondition states minimality in ``zipIdx`` / ``drop`` / ``take``
        # form: ``find_range_facts`` for both searches, then ``Refine.zipIdx_take_all_drop`` and ``Refine.drop_take_all``
        # (GPT-5.4, Verina basic_102, 2026-12-19)
        lex = re.search(r"\((\w+) : Array Int\) \((\w+) : Int\) \(h_precond", obligation.binders)
        if (lex and "zipIdx.all" in self.task.prelude and "¬ List.Pairwise" in self.task.prelude
                and obligation.statement.count(".find?") >= 2 and "List.range" in obligation.statement
                and "getD" in obligation.statement):
            arr, tgt = lex.groups()
            tactics.append(
                f"have _hpair : ∃ i j, i < j ∧ j < {arr}.size ∧ {arr}[i]! + {arr}[j]! = {tgt} := by\n    "
                f"unfold {pre} at h_precond\n    "
                "obtain ⟨_, _hp⟩ := h_precond\n    "
                "rw [List.pairwise_iff_getElem] at _hp\n    "
                "push_neg at _hp\n    "
                "obtain ⟨_i, _j, _hi, _hj, _hij, _hs⟩ := _hp\n    "
                "simp only [Array.length_toList] at _hi _hj\n    "
                "refine ⟨_i, _j, _hij, _hj, ?_⟩\n    "
                f"rw [getElem!_pos {arr} _i _hi, getElem!_pos {arr} _j _hj]; simpa using _hs\n  "
                "obtain ⟨_i0, _j0, _h01, _h0n, _h0s⟩ := _hpair\n  "
                f"unfold {post}\n  "
                "dsimp only\n  "
                "find_range_facts\n  "
                "obtain ⟨_o1, _o2, _o3⟩ := hfind0 ⟨_i0, by omega, by\n    "
                "simp only [decide_eq_true_eq]\n    "
                "first\n    "
                "| exact ⟨_j0 - _i0 - 1, by omega, by rw [show _i0 + 1 + (_j0 - _i0 - 1) = _j0 by omega]; exact _h0s⟩\n    "
                "| exact ⟨_j0, by omega, _h0s⟩⟩\n  "
                f"generalize ((List.range {arr}.size).find? _).getD _ = _I at *\n  "
                "simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and] at _o1 _o2\n  "
                "obtain ⟨_k1, _k2, _k3⟩ := hfind1 (by simpa using _o1)\n  "
                "generalize ((List.range _).find? _).getD _ = _K at *\n  "
                "simp only [decide_eq_true_eq, decide_eq_false_iff_not] at _k1 _k2\n  "
                f"have _hbang : ∀ x, x < {arr}.size → {arr}.toList[x]! = {arr}[x]! := by\n    "
                f"intro x hx; rw [getElem!_pos {arr}.toList x (by simpa using hx), getElem!_pos {arr} x hx]; simp\n  "
                "refine ⟨by omega, by omega, _k1, ?_, ?_⟩\n  "
                f"· apply Refine.zipIdx_take_all_drop {arr}.toList _I (fun a b => decide (a + b ≠ {tgt}))\n    "
                "intro i' j a b c\n    "
                "simp only [Array.length_toList] at c\n    "
                "rw [_hbang i' (by omega), _hbang j c]\n    "
                "simp only [ne_eq, decide_eq_true_eq]\n    "
                "have := _o2 i' a (j - i' - 1) (by omega)\n    "
                "rwa [show i' + 1 + (j - i' - 1) = j by omega] at this\n  "
                "· apply Refine.drop_take_all\n    "
                "intro k a b c\n    "
                "simp only [Array.length_toList] at c\n    "
                "rw [_hbang k c]\n    "
                "simp only [ne_eq, decide_eq_true_eq]\n    "
                "have := _k2 (k - _I - 1) (by omega)\n    "
                "rwa [show _I + 1 + (k - _I - 1) = k by omega] at this")
        # a ``find?`` over the standard enumeration of index pairs i < j < n in lexicographic order, ``(i, i + 1 + d)``,
        # against a postcondition asking for the lexicographically first pair (``zipIdx`` / ``drop`` / ``take``) or, when
        # nothing is found, ``List.Pairwise`` of the negation: ``Refine.find_pairs_first`` / ``Refine.mem_pairs_lt``
        # (GPT-5.4, Verina advanced_79, 2026-12-19)
        lexl = re.search(r"\((\w+) : List Int\) \((\w+) : Int\) \(h_precond", obligation.binders)
        enum = re.search(r"\(List\.range \(\(\S+ - (\w+)\) - 1\)\)\.map \(fun (\w+) => \(\1, \(\1 \+ 1\) \+ \2\)\)",
                         obligation.statement)
        if lexl and enum and ".find?" in obligation.statement and "zipIdx.all" in self.task.prelude:
            arr, tgt = lexl.groups()
            tactics.append(
                f"unfold {post}\n  "
                "generalize _hf : List.find? _ _ = _o\n  "
                "cases _o with\n  "
                "| none =>\n    "
                "rw [List.find?_eq_none] at _hf\n    "
                "rw [List.pairwise_iff_getElem]\n    "
                "intro i j hi hj hij\n    "
                "have := _hf (i, j) ((Refine.mem_pairs_lt _ _ _).mpr ⟨hij, hj⟩)\n    "
                "simp only [decide_eq_true_eq, beq_iff_eq] at this\n    "
                f"rwa [getElem!_pos {arr} i hi, getElem!_pos {arr} j hj] at this\n  "
                "| some _q =>\n    "
                "obtain ⟨i, j⟩ := _q\n    "
                "obtain ⟨h1, h2, h3, h4⟩ := Refine.find_pairs_first _ _ _ _ _hf\n    "
                "dsimp only\n    "
                "refine ⟨h1, h2, by simpa using h3, ?_, ?_⟩\n    "
                f"· apply Refine.zipIdx_take_all_drop {arr} i (fun a b => decide (a + b ≠ {tgt}))\n      "
                "intro i' j' a b c\n      "
                "have := h4 i' j' b c (Or.inl a)\n      "
                "simpa using this\n    "
                "· apply Refine.drop_take_all\n      "
                "intro k a b c\n      "
                "have := h4 i k a c (Or.inr ⟨rfl, b⟩)\n      "
                "simpa using this")
        # the longest increasing run as the maximum over the brute-force enumeration of increasing windows [s, e)
        # (``.max?.get!``): the maximum is a window's length (``Refine.max_get_spec``, ``Refine.mem_windows``), which
        # cannot be extended either way and no longer increasing window exists, since its length would be in the list too
        # (GPT-5.4, Verina advanced_30, 2026-12-19)
        win = re.search(r"\(List\.range' \((\w+) \+ 1\) \(\((\w+)\.length \+ 1\) - \(\1 \+ 1\)\)\)\.filter \(fun (\w+) => "
                        r"\(List\.range \(\(\3 - \1\) - 1\)\)\.all \(fun (\w+) => \2\[\1 \+ \4\]! < \2\[\(\1 \+ \4\) \+ 1\]!\)\)\)"
                        r"\.map \(fun \3 => \3 - \1\)\)\)\.max\?\.get!", obligation.statement)
        nonempty = win and re.search(rf"\((\w+) : ¬ \({re.escape(win.group(2))} = \[\]\)\)", obligation.binders)
        if win and nonempty:
            arr_w, h_ne = win.group(2), nonempty.group(1)
            tactics.append(WINDOW_MAX.replace("NUMS", arr_w).replace("HNE", h_ne).replace("POST", post))
        # an Option-valued state variable (``none`` = "not found yet"): split on it, then simp with the Bool/Prop forms of
        # a conjunction and "take of the whole list" (loop exit of a first-repeated-element search; Verina basic_27)
        for opt in re.findall(r"\((\w+) : Option [^()]+\)", obligation.binders):
            if re.search(rf"\b{re.escape(opt)}\b", obligation.statement):
                tactics.append(f"cases {opt} <;> simp_all [List.take_of_length_le, Bool.decide_and, String.length]")
                break
        # "the first repeated element is found at i": s[i] occurs in s.take i, which has no repeats (the invariant while
        # the result is still none), so the result some s[i] meets the "second occurrence" spec written with
        # ``zipIdx.findIdx`` (``Refine.second_occ_findIdx``) and occurs at least twice (GPT-5.4, Verina basic_27)
        rep = re.search(r"\((\w+) : (¬ )?\(\(?(\w+)\.toList\[(\w+)\]! ∈ \(\3\.toList\.take \4\)\)\)?\)", obligation.binders)
        if rep and "zipIdx.findIdx" in obligation.statement:
            h_m, neg, s_, i_ = rep.groups()
            grd = re.search(rf"\((\w+) : \(\((\w+) = none\) ∧ \({i_} < {s_}\.length\)\)\)", obligation.binders)
            inv = grd and re.search(rf"\((\w+) : \(\({i_} ≤ {s_}\.length\) ∧ \(match {grd.group(2)} with", obligation.binders)
            body = FIRST_REPEAT_NONE if neg else FIRST_REPEAT_STEP
            if grd and inv and (neg or f"some {s_}.toList[{i_}]!" in obligation.statement):
                tactics.append(re.sub(r"\bII\b", i_, body.replace("SS.", f"{s_}.").replace("HG", grd.group(1))
                                      .replace("HI", inv.group(1)).replace("HM", h_m)))
        # first duplicate by "second occurrence" (a task function SOCC l v = l.idxOf v + 1 + (l.drop (idxOf + 1)).idxOf v):
        # for each list LL passed to it and each Nat index II with LL[II]! in the obligation (GPT-5.4, Verina advanced_12)
        socc = re.search(r"def (\w+) \((\w+) : List (\w+)\) \((\w+) : \3\) : Nat :=\s*let (\w+) := \2\.idxOf \4\s*"
                         r"\5 \+ 1 \+ \(\2\.drop \(\5 \+ 1\)\)\.idxOf \4", self.task.prelude or "")
        if socc:
            fn = socc.group(1)
            text = obligation.binders + " " + obligation.statement
            for ll in dict.fromkeys(re.findall(rf"\b{re.escape(fn)} (\w+) ", obligation.statement)):
                for ii in dict.fromkeys(re.findall(rf"\b{re.escape(ll)}\[(\w+)\]!", text)):
                    if re.search(rf"\({re.escape(ii)} : Nat\)", obligation.binders):
                        tactics.append(re.sub(r"\bII\b", ii, re.sub(r"\bLL\b", ll, FIRST_DUP_STEP)).replace("SOCC", fn))
        # gas station (rotated prefix sums (start + j) % n): total gas below total cost, so no start completes the circuit and
        # the answer -1 meets the spec (``Refine.circuit_none``: one full round from any start leaves sum - sum; Verina advanced_8)
        cs = re.search(r"\((\w+) : \(\(?(\w+)\.sum\)? < \(?(\w+)\.sum\)?\)\)", obligation.binders)
        if cs and re.search(rf"{re.escape(post)} {cs.group(2)} {cs.group(3)} \(-1\)", obligation.statement) \
                and "% " + cs.group(2) + ".length" in (self.task.prelude or ""):
            h_, a_, b_ = cs.groups()
            tactics.append(
                f"(try unfold {pre} at h_precond)\n  "
                f"have _hn : {a_}.length = {b_}.length := by first | exact h_precond.2 | omega | simp_all\n  "
                f"have _h0 : 0 < {a_}.length := by first | exact h_precond.1 | omega | simp_all\n  "
                f"have _hc := Refine.circuit_none {a_} {b_} _hn _h0 {h_}\n  "
                f"unfold {post}\n  "
                "refine ⟨by norm_num, fun _ => _hc, fun h => by norm_num at h⟩")
        # map update then sort by key (task ``insert``/``find?`` over a ``Map`` structure; Verina basic_104)
        mu = re.search(r"\((\w+) : \((\w+) = \((\w+)\.entries\.foldl \(fun acc p => insert acc p\.1 p\.2\) (\w+)\)\)\)",
                       obligation.binders)
        mt = mu and re.search(rf"\({re.escape(mu.group(4))} : Map (\w+) (\w+)\)", obligation.binders)
        if mu and mt and f"{post} {mu.group(4)} {mu.group(3)} (Map.mk ({mu.group(2)}.entries.mergeSort" in obligation.statement \
                and "(fun p => ¬(p.1 == k)) ++ [(k, v)]" in (self.task.prelude or ""):
            h_, u_, b_, a_ = mu.groups()
            body = re.sub(r"\bMA\b", a_, re.sub(r"\bMB\b", b_, re.sub(r"\bUU\b", u_, MAP_UPDATE_SORT)))
            tactics.append(body.replace("HU", h_).replace("HPRE", "h_precond").replace("POST", post).replace("PRE", pre)
                           .replace("KK", mt.group(1)).replace("VV", mt.group(2)))
        # the same update written as a filter, ``(MA.entries.filter (fun p => !(MB.entries.any (fun q => q.1 == p.1))) ++
        # MB.entries).mergeSort ...`` (Verina basic_104's derivation): ``Refine.filter_append_alist_spec`` gives what
        # ``fold_insert_spec`` gives for the fold, the rest as above (2026-12-24; was a task-specific lemma)
        mf = re.search(rf"{re.escape(post)} (\w+) (\w+) \(Map\.mk \(\(\(\1\.entries\.filter \(fun p => !\(\2\.entries\.any "
                       r"\(fun q => q\.1 == p\.1\)\)\)\) \+\+ \2\.entries\)\.mergeSort", obligation.statement)
        mft = mf and re.search(rf"\({re.escape(mf.group(1))} : Map (\w+) (\w+)\)", obligation.binders)
        if mf and mft and "def find?" in (self.task.prelude or ""):
            a_, b_ = mf.groups()
            old = ("  obtain ⟨hU, hmem⟩ := Refine.fold_insert_spec Map.entries insert (fun m k v => rfl) MB.entries hn2 MA hn1\n"
                   "  rw [← HU] at hU hmem\n")
            new = ("  obtain ⟨hU, hmem⟩ := Refine.filter_append_alist_spec MA.entries MB.entries hn1 hn2\n"
                   "  generalize MA.entries.filter (fun p => !(MB.entries.any (fun q => q.1 == p.1))) ++ MB.entries = UL "
                   "at hU hmem ⊢\n")
            body = MAP_UPDATE_SORT.replace(old, new).replace("UU.entries", "UL")
            body = re.sub(r"\bMA\b", a_, re.sub(r"\bMB\b", b_, body))
            tactics.append(body.replace("HPRE", "h_precond").replace("POST", post).replace("PRE", pre)
                           .replace("KK", mft.group(1)).replace("VV", mft.group(2)))
        # the first repeated element found by ``find?`` over the indices, ``l[i]! ∈ l.take i``, then matched
        # (``Refine.first_rep_none``/``first_rep_some``; Verina basic_27's derivation, 2026-12-24; was task-specific)
        fr = re.search(r"\(List\.range ([\w.]+)\.length\)\.find\? \(fun (\w+) => decide \(\1\[\2\]! ∈ \(?\1\.take \2\)?\)\)",
                       obligation.statement)
        if fr and "match" in obligation.statement:
            tactics.append(f"unfold {post}\n  (try dsimp only)\n  generalize {fr.group(1)} = _cs\n"
                           "  cases _hf : (List.range _cs.length).find? (fun i => decide (_cs[i]! ∈ _cs.take i)) with\n"
                           "  | none => exact Refine.first_rep_none _cs _hf\n"
                           "  | some _k => exact Refine.first_rep_some _cs _k _hf")
        # first repeated character, two more designs: the exit of "scan while s[i] is new" and a direct
        # ``zipIdx.findIdx`` for the first non-first occurrence (Verina basic_27)
        some_close = lambda s_, i_: re.sub(r"\bII\b", i_, FIRST_REPEAT_SOME.replace("SS.", f"{s_}.").replace("POST", post))
        inv = re.search(r"\((\w+) : \(\((\w+) ≤ (\w+)(?:\.toList)?\.length\) ∧ \(List\.Pairwise \(fun (\w+) (\w+) => \4 ≠ \5\) "
                        r"\(\3\.toList\.take \2\)\)\)\)", obligation.binders)
        if inv:
            h_i, i_, s_ = inv.group(1), inv.group(2), inv.group(3)
            grd = re.search(rf"\((\w+) : ¬ \(\({i_} < {s_}(?:\.toList)?\.length\) ∧ ([^\n]*?)\)\)(?= \(|$)", obligation.binders)
            st = obligation.statement
            if grd and f"{s_}.toList[{i_}]!" in grd.group(2) and f"{s_}.toList.take {i_}" in grd.group(2) \
                    and f"some {s_}.toList[{i_}]!" in st and "none" in st and "if " in st:
                body = FIRST_REPEAT_EXIT.replace("SOME", some_close(s_, i_).replace("\n  ", "\n    "))
                tactics.append(re.sub(r"\bII\b", i_, body.replace("SS.", f"{s_}.").replace("POST", post)
                                      .replace("HI", h_i).replace("HG", grd.group(1))))
        nfi = re.search(r"\((\w+) : \((\w+) = \((\w+)\.toList\.zipIdx\.findIdx \(fun \((\w+), (\w+)\) => \5 ≠ "
                        r"\(\3\.toList\.idxOf \4\)\)\)\)\)", obligation.binders)
        if nfi and f"some {nfi.group(3)}.toList[" in obligation.statement:
            h_h, i_, s_ = nfi.group(1), nfi.group(2), nfi.group(3)
            hn = re.search(rf"\((\w+) : ¬ \(List\.Pairwise \(fun (\w+) (\w+) => \2 ≠ \3\) {s_}\.toList\)\)", obligation.binders)
            if hn:
                body = FIRST_NONFIRST.replace("SOME", some_close(s_, i_))
                tactics.append(re.sub(r"\bII\b", i_, body.replace("SS.", f"{s_}.").replace("HN", hn.group(1))
                                      .replace("HH", h_h)))
        # the ``if c < b then c else b`` fold from a list's head (he_129): the list is nonempty by assumption, by simp,
        # or (TASK-SPECIFIC) for the grid walks of he_129
        key = ".foldl (fun b c => if c < b then c else b) ("
        k_ = obligation.statement.find(key)
        if k_ > 0:
            st = obligation.statement
            start_ = k_ + len(key) - 1
            ll = st[start_ + 1:_balanced(st, start_) - 1]
            if st[_balanced(st, start_):].startswith(".head!") and st[:k_].endswith("(" + ll + ")"):
                nonempty = "first | assumption | simp_all | decide"
                wk = re.search(r"walksOf (\w+)\.length (\w+)", ll)
                if wk and "def walksOf" in (self.task.prelude or "") and "def stepsFrom" in (self.task.prelude or ""):
                    nonempty = (WALKS_NONEMPTY.replace("GG", wk.group(1)).replace("KK", wk.group(2))
                                .replace("PRE", pre))
                tactics.append(IFMIN_FOLD.replace("NONEMPTY", nonempty).replace("LL", ll).replace("POST", post))
        # most frequent items with their counts (he_111)
        mp = re.search(r"\.dedup\.filter \(fun (\w+) => \((.+?)\.count \1\) == ", obligation.statement)
        if mp and f".map (fun {mp.group(1)} => ({mp.group(1)}, {mp.group(2)}.count {mp.group(1)}))" in obligation.statement:
            tactics.append(MODE_PAIRS.replace("XX", mp.group(2)).replace("POST", post))
        # exit of the scan splitting balanced brackets into minimal groups (he_001): invariant
        # ``groups.flatten ++ cur = F.take i`` with "every nonempty prefix of cur has more opens", result ``groups.map String.mk``
        ge = re.search(r"\((\w+) : \(\((\w+) ≤ (\(.+?\))\.length\) ∧ \(\(\((\w+)\.flatten \+\+ (\w+)\) = \(\3\.take \2\)\)",
                       obligation.binders)
        cc = re.search(r"\.count '(.)'\) < \(\(\w+\.take \w+\)\.count '(.)'\)", obligation.binders)
        if ge and cc and f"{post} " not in obligation.statement:
            h_, i_, f_, g_, c_ = ge.groups()
            hg = re.search(rf"\((\w+) : \({i_} < {re.escape(f_)}\.length\)\)", obligation.binders)
            hc = re.search(rf"\((\w+) : (?:¬ )?\(\(\({c_} \+\+ \[{re.escape(f_)}\[{i_}\]!\]\)\.count '(.)'\) = ",
                           obligation.binders)
            if hg and hc:
                tactics.append(GROUPS_STEP.replace("HPRE", "h_precond.1").replace("HH", h_).replace("HG", hg.group(1))
                               .replace("HC", hc.group(1)).replace("II", i_).replace("CUR", c_).replace("GRP", g_)
                               .replace("'OO'", f"'{cc.group(2)}'").replace("'CC'", f"'{cc.group(1)}'"))
        if ge and cc and f"{post} " in obligation.statement and f"({ge.group(4)}.map String.mk)" in obligation.statement:
            h_, i_, f_, g_, c_ = ge.groups()
            tactics.append(GROUPS_EXIT.replace("HPRE", "h_precond.1").replace("HH", h_).replace("II", i_)
                           .replace("FF", f_).replace("CUR", c_).replace("GRP", g_)
                           .replace("'OO'", f"'{cc.group(2)}'").replace("'CC'", f"'{cc.group(1)}'"))
        # GPT-5.4's HumanEval designs (2026-12-21): the max of a filtered range (he_059), the nearest integer by the
        # fractional part (he_099), the histogram with ``max(...)`` (he_111), the least walk value as ``min(...)`` (he_129)
        st = obligation.statement
        for k_ in [m.start() for m in re.finditer(r"\)\.max\?\.get!", st)]:
            depth, j_ = 0, k_
            while j_ >= 0:
                depth += {")": 1, "(": -1}.get(st[j_], 0)
                if depth == 0:
                    break
                j_ -= 1
            ll = st[j_ + 1:k_]
            if ll.startswith("(List.range (") and ".filter (fun " in ll:
                dv = re.search(r"∣ (\w+)\)", ll)
                wit = (MAX_FILTER_PRIME_WITNESS.replace("NN", dv.group(1)).replace("PRE", pre)
                       if dv and "Nat.Prime" in ll else "simp_all")
                tactics.append(MAX_FILTER.replace("WITNESS", wit).replace("LL", ll).replace("POST", post))
                break
        post_def = (self.task.prelude or "").split(f"def {post}", 1)[-1][:800]
        if "< 1 / 2 ∨" in post_def and "(result : ℚ)|" in post_def and re.search(r"⌊|Rat\.floor|Rat\.ceil",
                                                                                     obligation.binders + st):
            prep = []
            for h_, v_ in re.findall(r"\((\w+) : \(?(\w+) = ", obligation.binders):
                if re.search(rf"\({v_} : ", obligation.binders):
                    prep.append(f"(try rw [← {h_}])")
            for h_ in re.findall(r"\((\w+) : ¬ \(", obligation.binders):
                prep.append(f"(try simp only [not_lt, not_le] at {h_})")
            for x_ in sorted(set(re.findall(r"⌊([^⌊⌋]+)⌋₊", obligation.binders + " " + st))):
                prep.append(f"(try have := Nat.floor_le (show (0 : ℚ) ≤ {x_} by linarith))")
                prep.append(f"(try have := Nat.lt_floor_add_one ({x_}))")
                prep.append(f"(try have := Nat.cast_nonneg (α := ℚ) ⌊{x_}⌋₊)")
            arg_ = r"(\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|\w+)"
            for x_ in sorted(set(re.findall(r"Rat\.floor " + arg_, obligation.binders + " " + st))):
                prep.append(f"(try have := Rat.floor_le {x_})")
                prep.append(f"(try have := Rat.lt_floor (x := {x_}))")
            for x_ in sorted(set(re.findall(r"Rat\.ceil " + arg_, obligation.binders + " " + st))):
                prep.append(f"(try have := Rat.le_ceil (x := {x_}))")
                prep.append(f"(try have := Rat.ceil_lt (x := {x_}))")
            tactics.append(ROUND_NEAREST.replace("PREP", "\n  ".join(prep) or "skip").replace("POST", post))
        if ".dedup.filter (fun " in st and ".max?.get!" in st and re.search(r"\.map \(fun (\w+) => \(\1, ", st):
            tactics.append(f"(try unfold {post}); (try dsimp only)\n  exact Refine.mode_pairs_gen _ _ _ (fun w => by simp) "
                           "(Refine.count_le_max_get _).1 (Refine.count_le_max_get _).2")
        k_ = st.find(").min?.get!")
        if k_ > 0:
            depth, j_ = 0, k_
            while j_ >= 0:
                depth += {")": 1, "(": -1}.get(st[j_], 0)
                if depth == 0:
                    break
                j_ -= 1
            ll = st[j_ + 1:k_]
            nonempty = "first | assumption | simp_all | decide"
            wk = re.search(r"walksOf (\w+)\.length (\w+)", ll)
            if wk and "def walksOf" in (self.task.prelude or "") and "def stepsFrom" in (self.task.prelude or ""):
                nonempty = WALKS_NONEMPTY.replace("GG", wk.group(1)).replace("KK", wk.group(2)).replace("PRE", pre)
            tactics.append(MIN_GET.replace("NONEMPTY", nonempty).replace("LL", ll).replace("POST", post))
        tactics += extremum_tactics(obligation.statement, post, pre)
        tactics += search_tactics(obligation.statement, post)
        tactics += chunk_tactics(obligation.statement, post, pre, self.task.prelude)
        tactics += closest_sorted_tactics(obligation.statement, post, pre)
        tactics += running_extremum_tactics(obligation.statement, obligation.binders)
        kd =re.search(r"\(\((\w+) \+ 1, min (\w+)\[\1\]! \((\w+) \+ \2\[\1\]!\), "
                       r"min (\w+) \(min \2\[\1\]! \(\3 \+ \2\[\1\]!\)\)\)\)", obligation.statement)
        if kd and f"(({kd.group(2)}.drop " in obligation.binders:
            hs_ = re.findall(r"\((\w+) : \(\([^\n]*? ∧ ", obligation.binders)
            proj = "first | assumption" + "".join(f" | exact {h}{'.2' * d}{e}" for h in hs_ for d in range(9) for e in (".1", ""))
            tactics.append(KADANE_MIN.replace("PROJ", proj).replace("LL", kd.group(2)).replace("II", kd.group(1)).replace("CC", kd.group(3))
                           .replace("BB", kd.group(4)).replace("POST", post))
        # "not found" in a 2-D array with rows of equal size: no index pair (i, j) with j < a[0]!.size holds the key, so
        # every row avoids it (``Refine.all_all_ne_of_no_index``, the row sizes from the precondition; Verina basic_90)
        nf = re.search(r"\((\w+) : ¬ \(∃ (\w+), \(\2 < (\w+)\.size\) ∧ \(∃ (\w+), \(\4 < \3\[0\]!\.size\) ∧ "
                       r"\(\(\3\[\2\]!\)\[\4\]! = (\w+)\)\)\)\)", obligation.binders)
        if nf and re.search(rf"\({re.escape(nf.group(3))} : Array \(Array ", obligation.binders):
            h_, _, arr2, _, key_ = nf.groups()
            tactics.append(
                f"(try unfold {pre} at h_precond); (try casesm* _ ∧ _)\n  "
                f"have _hall := Refine.all_all_ne_of_no_index {arr2} {key_} (by assumption) (by omega) {h_}\n  "
                f"(try unfold {post} at *)\n  "
                "simp_all")
        # a loop step that appends to a list fed to the task's own recursive "map then concatenate" function f
        # (``decodeRLE``: ``| (c, n) :: tail => ... ++ f tail``): f (xs ++ ys) = f xs ++ f ys by induction, the prefix
        # ``take (i + 1)`` by one element, and the "adjacent members differ" invariant at the new last position from the
        # step's case condition (GPT-5.4, Verina advanced_67, 2026-12-18)
        for m in re.finditer(r"(?m)^def\s+([A-Za-z_][\w']*)\s*\((\w+)\s*:\s*List (?:\([^)]*\)|\w+)\)\s*:\s*(?:String|List [^:]+?)\s*:=",
                             self.task.prelude):
            f = m.group(1)
            body = self.task.prelude[m.end():].split("\ndef ", 1)[0]
            if f not in self._recursive_defs() or not re.search(rf"\+\+ \(?{re.escape(f)} \w+", body):
                continue
            # the appended list xs: ``f (xs ++ [...])`` directly, or ``xs ++ [...]`` fed to the loop invariant's lambda
            # (``(fun i acc => ... f acc ...) (i + 1, acc ++ [...]).1 (...).2``) with ``f xs`` in the hypotheses
            xs = next((x for x in re.findall(r"(?<![\w.!\]])(\w+) \+\+ \[", obligation.statement)
                       if f"{f} ({x} ++ [" in obligation.statement or re.search(rf"\b{re.escape(f)} {x}\b", obligation.binders)),
                      None)
            if xs is None:
                continue
            tactics.append(
                "have str_mk_append : ∀ (a b : List Char), String.mk (a ++ b) = String.mk a ++ String.mk b := by\n    "
                "intro a b; apply String.ext; rw [String.toList_append]; simp only [Refine.string_toList_mk]\n  "
                f"have f_append : ∀ xs ys, {f} (xs ++ ys) = {f} xs ++ {f} ys := by\n    "
                "intro xs ys; induction xs with\n    "
                f"| nil => simp [{f}]\n    "
                f"| cons p t ih => simp only [List.cons_append, {f}, ih]; first | rw [String.append_assoc] | "
                "simp [List.append_assoc]\n  "
                f"(try unfold {post} at *); (try unfold {pre} at *)\n  "
                "(try beta_reduce); (try simp -simprocs only [] )\n  "
                "(try intros); (try casesm* _ ∧ _)\n  "
                "(repeat' apply And.intro) <;> (try intros) <;> first\n    | omega\n    "
                f"| (rw [f_append, ‹{f} _ = _›, Refine.take_succ_bang _ _ (by omega), str_mk_append]; simp [{f}])\n    "
                "| (simp only [List.mem_append, List.mem_singleton] at *; grind)\n    "
                "| (simp only [List.length_append, List.length_singleton] at *\n       "
                "rename_i j hj\n       "
                f"rcases Nat.lt_or_ge (j + 1) {xs}.length with h' | h'\n       "
                "· rw [Refine.getElem_bang_append_lt _ _ _ (by omega), Refine.getElem_bang_append_lt _ _ _ h']; grind\n       "
                f"· have hj' : j + 1 = {xs}.length := by omega\n         "
                "rw [Refine.getElem_bang_append_lt _ _ _ (by omega), hj', Refine.getElem_bang_append_length]\n         "
                "simp only [List.getElem!_cons_zero]; rcases ‹_ ∨ _› with h | h\n         "
                "· omega\n         "
                f"· rwa [show j = {xs}.length - 1 by omega])")
            break
        # "add s[i] to acc unless it is there" (dedup keeping the first occurrence): the prefix grows by s[i], counts stay
        # 1, and the order by first occurrence in s is kept, as s[i] is not in s.take i (GPT-5.4, Verina basic_89)
        new = re.search(r"¬ ?\(?(\w+)\[(\w+)\]! ∈ (\w+)\)?", obligation.binders)
        if new and f"{new.group(3)} ++ [{new.group(1)}[{new.group(2)}]!]" in obligation.statement:
            s_, i_, acc = new.groups()
            tactics.append(
                f"(try unfold {post} at *); (try unfold {pre} at *); (try intros); (try casesm* _ ∧ _)\n  "
                "simp only [List.all_eq_true, decide_eq_true_eq] at *\n  "
                f"have htake : {s_}.take ({i_} + 1) = {s_}.take {i_} ++ [{s_}[{i_}]!] := Refine.take_succ_bang {s_} {i_} (by omega)\n  "
                f"have hsi : {s_}[{i_}]? = some {s_}[{i_}]! := by rw [getElem!_pos {s_} {i_} (by omega)]; "
                "exact List.getElem?_eq_getElem (by omega)\n  "
                f"have hxs : {s_}[{i_}]! ∉ {s_}.take {i_} := fun h => ‹¬ _ ∈ {acc}› (‹∀ x ∈ {s_}.take {i_}, x ∈ {acc}› _ h)\n  "
                f"generalize {s_}[{i_}]! = _x at *\n  "
                "rw [htake]\n  "
                "(repeat' apply And.intro) <;> first\n    | omega\n    "
                "| (intro a ha; simp only [List.mem_append, List.mem_singleton] at ha ⊢; rcases ha with ha | ha <;> simp_all <;> done)\n    "
                "| (intro a ha; rw [List.count_append]; simp only [List.mem_append, List.mem_singleton] at ha\n       "
                "rcases ha with ha | rfl\n       "
                f"· have hne : a ≠ _x := fun e => ‹¬ _ ∈ {acc}› (e ▸ ha)\n         "
                f"simp [List.count_singleton, hne, Ne.symm hne, ‹∀ x ∈ {acc}, List.count x {acc} = 1› a ha]\n       "
                f"· rw [List.count_eq_zero_of_not_mem ‹¬ _ ∈ {acc}›]; simp)\n    "
                "| (rw [List.pairwise_append]; refine ⟨?_, List.pairwise_singleton _ _, ?_⟩\n       "
                f"· refine List.Pairwise.imp_of_mem ?_ ‹List.Pairwise _ {acc}›\n         "
                "intro a b ha hb h hlt; apply h; rwa [List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb] at hlt\n       "
                "· intro a ha b hb _; rw [List.mem_singleton] at hb; subst hb\n         "
                f"have := Refine.idxOf_take_lt_int {s_} {i_} a (‹∀ x ∈ {acc}, x ∈ {s_}.take {i_}› a ha)\n         "
                f"have := Refine.idxOf_ge_of_not_mem_take_int {s_} {i_} _ hsi hxs; omega)")
        # the head of a merge-sorted list (``sorted(l, key)[0]``): a member below every member
        # (``mergeSort_head_facts``, the comparison's transitivity and totality by grind; issue #2, advanced_71)
        for lst, cmp in _mergesort_heads(obligation.statement)[:2]:
            tactics.append(start + "(try intros); (try dsimp only at *); "
                           f"have hms := Refine.mergeSort_head_facts ({cmp}) {lst} "
                           "(by first | assumption | simp_all | grind) "
                           "(by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; grind) "
                           "(by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; grind); "
                           f"generalize ({lst}.mergeSort ({cmp}))[0]! = r at hms ⊢; "
                           "simp only [decide_eq_true_eq] at hms; obtain ⟨hms1, hms2⟩ := hms; "
                           "(repeat' apply And.intro) <;> (try intros) <;> first | assumption | grind")
        # the minimum/maximum folded from any seed (``foldl min nums[0]! L``): it is the seed or a member of L, and bounds
        # the seed and every member (``foldl_min_facts``); the fold generalised, each conjunct by grind or by witnesses
        # (the seed's own witness: he_114, the one-element subarray; issue #2)
        for op, seed, lst in [f for f in _fold_extrema(obligation.statement)
                              if not (f[0] == "max" and (f[1] == "0" or "headD" in f[1]))][:2]:
            mem = "simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_cons] at *"
            tactics.append(start + "(try intros); (try dsimp only at *); "
                           f"have hff := Refine.foldl_{op}_facts {lst} {seed}; "
                           f"generalize List.foldl {op} {seed} {lst} = r at hff ⊢; "
                           "obtain ⟨hff1, hff2, hff3⟩ := hff; (repeat' apply And.intro) <;> (try intros) <;> "
                           # (grind last: on a flatMap it spent the whole heartbeat budget before the witnesses, he_114)
                           "first | (refine hff3 _ ?_; " + mem + "; wit_search) | "
                           "(rcases hff1 with hff1 | hff1 <;> (try subst hff1) <;> (try " + mem + ") <;> "
                           "(try casesm* ∃ _, _, _ ∧ _) <;> (try subst_vars) <;> first | "
                           # the seed ``l[0]!`` of a non-empty list: its witness (the one-element slice) shows once l
                           # is ``hd :: tl`` (split first: a failing ``wit_search`` spends the heartbeats of the rest)
                           "(obtain ⟨_hd, _tl, rfl⟩ := List.exists_cons_of_ne_nil ‹_ ≠ []›; "
                           "first | wit_search | (refine ⟨1, ?_, 0, ?_, ?_⟩ <;> simp)) | wit_search) | grind")
        # the same value written another way (gpt-5.4-mini, Verina 2026-11-13): ``max(l)`` is ``l.max?.get!``, the first of a
        # filter is ``(l.filter p)[0]!``, a search is a fold with ``||``; rewritten to the forms the tactics below are written
        # for (``foldl max (headD 0)``, ``find? … |>.getD``, ``any``), and the gates read the statement as rewritten
        stmt = obligation.statement
        if ".max?.get!" in stmt or ".min?.get!" in stmt:
            stmt += " foldl max"
        if re.search(r"foldl \(fun (\w+) (\w+) => if \2 (?:>|≥) \1 then \2 else \1\) 0", stmt):
            stmt += " foldl max 0"
        # (the largest `f l` over the list itself, ``if ↑l.length > acc then ↑l.length else acc``: ``foldl_ite_gt_map``,
        # gpt-oss-120b, Verina advanced_24, 2026-11-16)
        elif re.search(r"foldl \(fun (\w+) (\w+) => if (.+?) > \1 then \3 else \1\) 0", stmt):
            stmt += " foldl max 0"
        if ".filter" in stmt and ("[0]!" in stmt or ".head!" in stmt or "[0]" in stmt):
            stmt += " find? getD"
        if "foldl" in stmt and ("∨" in stmt or "||" in stmt) and "List.range" in stmt:
            stmt += " .any"
        definition = self.task.prelude.split(f"def {post}", 1)
        if "∃" in obligation.statement or (len(definition) > 1 and "∃" in definition[1].split("\ndef ", 1)[0]):
            # (a result chosen by ``if``, a postcondition ``A ∨ ∃ i, ...``: he_135's loop exit)
            tactics.append(start + "(try intros); (try split_ifs) <;> (try casesm* _ ∧ _, Exists _) <;> wit_search")
            # ... with the disjunctions of the hypotheses split too (he_118: the invariant is "none so far, or the last one
            # found is c")
            tactics.append(start + "(try intros); (try split_ifs) <;> (try casesm* _ ∧ _, Exists _, _ ∨ _) <;> "
                                   "(try subst_vars) <;> wit_search")
        # members to indices, in the hypotheses too, then grind (he_090: the hypotheses state the loop's facts by index,
        # the postcondition by members; the cascade turns only the goal)
        tactics.append(start + "simp only [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.mem_iff_idx] at *; "
                               "first | grind | wit_search")
        # the conjuncts of a closed form one by one, by a library lemma, by evaluation once the variables are
        # substituted, or by grind with the library
        tactics.append(start + "(repeat' apply And.intro) <;> (try intros) <;> (try casesm* _ ∧ _) <;> "
                               "first | lib_apply | (simp_all; done) | (subst_vars; decide) | "
                               "(subst_vars; simp; done) | (subst_vars; simp; rfl) | (subst_vars; simp; decide) | lib_grind")
        # ... or evaluated whole by the construction lemmas (``EVAL_SET``: ``Nat.toDigits 2 v`` is a binary numeral of v,
        # he_079, he_084, he_103), the rest by grind with the library
        tactics.append(start + f"simp [{EVAL_SET}] <;> first | done | lib_grind")
        # characters: a map over a string whose letters all satisfy a class (lowercase, uppercase, digit) is decided letter
        # by letter on the class's finitely many codes (he_050: shifting by 21 then by 5 is the identity on 'a'..'z').
        # ``lower_cases`` & co. are not in the library lists: their conclusion ``P c`` would unify with any goal
        cases = ("first | assumption | exact Refine.lower_cases _ (by decide) | exact Refine.upper_cases _ (by decide) | "
                 "exact Refine.digit_cases _ (by decide)")
        tactics.append(start + "(repeat' apply And.intro) <;> (try simp only [List.map_map]) <;> first | "
                               f"(apply Refine.map_eq_self_of_all <;> {cases}) | (apply Refine.all_map_of_all <;> {cases})")
        # the task's own non-recursive helpers unfolded, the constructions rewritten by the library (``EVAL_SET``), then
        # each conjunct by a library lemma or the whole cascade (he_033: ``atMod 3`` of the result is the sorted list
        # by ``gather_scatter3``, and a sorted list is sorted)
        plain = [f for f in self._task_defs() if f not in self._recursive_defs()]
        if plain:
            tactics.append(f"simp only [{post}, {', '.join(plain)}, List.length_map, List.length_range] at *; "
                           f"(try simp only [{EVAL_SET}]); (repeat' apply And.intro) <;> (try intros) <;> "
                           "first | trivial | lib_apply | auto_close")
        # the maximum of a list the postcondition builds by brute force (all subarrays, subsequences, common subsequences):
        # ``L.foldl max d`` is a member of L and bounds it once L is not empty (``maxlist_*``); L is not empty by its length,
        # by a witness (the empty subarray, the empty subsequence, a one-element list after splitting an input list), or
        # after a split on the input's ``match`` (Verina advanced_2, 3, 4, 28, 29, 43, 45, 46, 75)
        # (folded from the list's own first element, ``l[0]!`` or ``l.head!``, the list often a name bound by an equation:
        # substituted, the seed rewritten to ``headD 0``; Verina advanced_45)
        seeded = re.search(r"foldl \(fun (\w+) (\w+) => if \2 (?:>|≥) \1 then \2 else \1\) \(?[\w.]+(?:\[0\]!|\.head!)", stmt)
        if seeded:
            stmt += " foldl max"
        if "foldl max" in stmt:
            tactics.append(self._max_tactic(obligation, plain))
            if ".max?.get!" in obligation.statement:
                tactics.append(self._max_tactic(obligation, plain, NORMALIZE_ZERO))
            if seeded:
                tactics.append(self._max_tactic(obligation, plain, "(try subst_vars); " + NORMALIZE + "(try simp only "
                                                "[Refine.getElem_zero_bang_eq_headD_int, Refine.head_bang_eq_headD_int, "
                                                "List.map_id'] at *); "))
        # a bounded search for a witness, ``(range (n + 1)).any p`` against the postcondition's ``∃ m, p m``: equivalent once
        # every witness is at most n (``any_range_iff``), a power ``b ^ m`` is at least m and a digit past the number's
        # length is 0 (Verina advanced_14, advanced_20)
        if "List.range" in stmt and ".any" in stmt:
            bound = ("intro m hm; simp only [beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true] at hm; first "
                     "| (rw [hm]; apply Refine.le_pow_self'; norm_num; done) | (rw [← hm]; apply Refine.le_pow_self'; norm_num; done) "
                     "| (by_contra hc; rw [Refine.div_pow_eq_zero_of_lt] at hm <;> first | (simp at hm; done) | omega | (norm_num; done)) "
                     "| omega")
            tactics.append(f"unfold {post}; (try unfold {pre} at *); {NORMALIZE}"
                           "(try simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]); "
                           f"rw [Refine.any_range_iff]; all_goals first | ({bound}) | exact Iff.rfl | (simp; done) | "
                           "(simp [eq_comm]; done)")
            # ... a square, ``(range (n + 1)).any (fun i => i * i = n)``: a witness is at most n since i ≤ i * i (Verina
            # basic_48: a perfect square)
            if "*" in stmt:
                tactics.append(f"unfold {post}; (try unfold {pre} at *); "
                               "simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]; constructor <;> first "
                               "| (rintro ⟨i, _, h⟩; exact ⟨i, h⟩) "
                               "| (rintro ⟨i, h⟩; exact ⟨i, by nlinarith [Nat.le_mul_self i], h⟩)")
        # an integer square root against ``∃ i, i * i = n`` (Verina basic_48)
        if "Nat.sqrt" in stmt:
            tactics.append(f"unfold {post}; (try unfold {pre} at *); first | (rw [Nat.exists_mul_self]; simp; done) "
                           "| (simp [Nat.exists_mul_self]; done) | (simp [Nat.exists_mul_self']; done)")
        split = "(try intros); (repeat' apply And.intro) <;> (try intros) <;> (try casesm* _ ∧ _)"
        # a polynomial identity over Nat with a subtraction (``2 * i - 1``): split the variable at 0, then the subtraction
        # normalises away and ``nlinarith`` closes the step (Verina basic_7: a sum of odd squares)
        if " - " in obligation.statement and "*" in obligation.statement:
            for var, typ in _binder_types(obligation.binders)[:3]:
                if typ in ("Nat", "ℕ"):
                    tactics.append(start + f"{split} <;> first | omega | (rcases {var} with _ | {var} <;> "
                                           "norm_num [Nat.mul_add, Nat.add_mul] at * <;> nlinarith)")
        # an ordering kept as a ``Pairwise`` fact implies a weaker ``Pairwise`` (Verina basic_89: ``a`` before ``b`` in the
        # input, so also when ``a`` is before ``b`` in the result)
        if "Pairwise" in obligation.statement or "Pairwise" in self.task.prelude:
            tactics.append(start + f"{split} <;> first | (apply List.Pairwise.imp _ ‹List.Pairwise _ _›; intros; assumption) "
                                   "| grind")
        # conjunctions split through their implications, arrays to indices, then by arithmetic: Nat casts into Int
        # (Verina basic_81: ``x / y * y + x % y = x`` and ``x % y < y`` as Int), a position and what follows it in an
        # array (basic_46)
        through = (f"(try unfold {post} {pre} at *); (try simp only [{post}] at *); "
                   "(repeat' (first | apply And.intro | intro)) <;> (try casesm* _ ∧ _)")
        tactics.append(through + " <;> (try simp only [Int.ofNat_eq_coe, List.all_eq_true, decide_eq_true_eq, "
                       "Refine.forall_mem_drop_toList_iff, Refine.forall_mem_toList_iff_idx] at *) <;> first "
                       "| (exfalso; contradiction) | omega | positivity | (norm_cast; apply Nat.div_add_mod') "
                       "| (norm_cast; apply Nat.mod_lt; omega) | grind")
        # ... with ``all``/``any`` over arrays and ranges as quantifiers, and an index split at 0 for a fact stated at ``i + 1``
        # (Verina basic_108: every prefix sum is ``s[0] = 0`` or ``s[i + 1]``, which is not negative)
        tactics.append(through + " <;> (try simp only [Array.all_eq_true, List.any_eq_false, List.mem_range, decide_eq_true_eq, "
                       "not_lt, ge_iff_le] at *) <;> first | omega | grind "
                       "| (intro k hk; rw [← getElem!_pos _ k hk]; rcases k with _ | k <;> grind)")
        # a result found by ``find?`` with a default: split on what ``find?`` returns; found, the element satisfies the
        # predicate and is in the list, not found, no element does; then counting facts (Verina advanced_11: a majority
        # leaves every other value at most half, ``filter_le_half_or_eq``; advanced_54: a
        # list of n distinct values up to n misses exactly one of 0..n, ``range_not_subset``, ``missing_unique``; advanced_55:
        # the most frequent element, the largest count is attained, ``not_all_ne_max_dec``)
        if "find?" in stmt and "getD" in stmt:
            # two different values cannot both occur more than half the time (advanced_35 written as ``filter(p)[0]``):
            # the found value's count and the other one's, over each list the obligation binds
            pair = "".join(f"| (have hc1 := of_decide_eq_true hfs; have hc2 := Refine.count_pair_le {v} _ _ ‹_ ≠ _›; omega) "
                           for v, typ in _binder_types(obligation.binders) if typ.startswith("List"))
            tactics.append(f"unfold {post}; {NORMALIZE}(try simp only [{pre}] at h_precond); (try dsimp only); (try intros); "
                           "unfold Option.getD; split <;> (try simp only [List.find?_eq_none] at *) <;> "
                           "(try (have hfs := List.find?_some ‹List.find? _ _ = some _›; "
                           "have hfm := List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)) <;> "
                           "(try simp only [decide_eq_true_eq, List.all_eq_true, not_lt] at *) <;> (try casesm* _ ∧ _) <;> "
                           "(repeat' (first | apply And.intro | intro)) <;> first | (exfalso; contradiction) | assumption "
                           "| omega | (left; assumption) | (exact Refine.filter_le_half_or_eq _ _ _ ‹_›) "
                           "| (right; exact ⟨‹_›, fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›⟩) "
                           "| (exfalso; exact Refine.range_not_subset _ ‹_›) "
                           "| (apply Refine.missing_unique _ _ _ _ hfm hfs <;> assumption) "
                           "| (exfalso; exact Refine.not_all_ne_max_dec _ _ ‹_› ‹_›) "
                           "| (simp only [List.all_eq_true, decide_eq_true_eq]; intro x hx; rw [of_decide_eq_true hfs]; "
                           "apply Refine.le_foldl_max; exact List.mem_map_of_mem hx) "
                           "| (simp only [of_decide_eq_true hfs]; rw [List.head?_filter]; assumption) "
                           + pair + "| (simp; done) | grind")
        # ``(l.find? p).getD d`` as the witness of a ``bind`` whose property is ``x ∈ l ∧ p x``, under a hypothesis that some
        # element satisfies ``p``: found, it is in the list and satisfies ``p``; not found contradicts the hypothesis (Verina
        # advanced_11: the majority element named before it is returned)
        if "find?" in stmt and "getD" in stmt:
            tactics.append("(try beta_reduce); (try intros); unfold Option.getD; split <;> "
                           "(try simp only [List.find?_eq_none] at *) <;> "
                           "(try (have hfs := List.find?_some ‹List.find? _ _ = some _›; "
                           "have hfm := List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)) <;> "
                           "(try simp only [decide_eq_true_eq] at *) <;> first | exact ⟨hfm, hfs⟩ | exact hfs | exact hfm "
                           "| (exfalso; obtain ⟨_, hx, hp⟩ := ‹∃ _ ∈ _, _›; exact absurd hp (by simpa using ‹∀ _ ∈ _, _› _ hx)) "
                           "| grind")
            # ... the witness's existence from the precondition "exactly one count is 1" (``count_one_exists``), the
            # task's filter helper read as a count (gpt-oss-120b, Verina advanced_1: ``bind`` "occurs once", then find?)
            leq = "".join(f"{h.name}, " for h in self.helpers if h.name.startswith("auto_libeq_"))
            tactics.append(f"(try beta_reduce); (try unfold {pre} at h_precond); (try dsimp only at *); "
                           f"(try simp only [{leq}Refine.filter_eq_length_count] at *); (try casesm* _ ∧ _); (try intros); "
                           "unfold Option.getD; split <;> (try simp only [List.find?_eq_none] at *) <;> "
                           "(try (have hfs := List.find?_some ‹List.find? _ _ = some _›; "
                           "have hfm := List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)) <;> "
                           "(try simp only [decide_eq_true_eq] at *) <;> first | exact ⟨hfm, hfs⟩ | exact hfs | exact hfm "
                           "| (exfalso; obtain ⟨x, hx, hc⟩ := Refine.count_one_exists _ ‹_›; simp_all)")
        # the longest list with a property, ``(L.map List.length).foldl max 0`` cast to Int: the empty list is in ``L`` (by
        # induction along the postcondition's own ``let rec`` generator, e.g. all subsequences), so the maximum is attained
        # and bounds every length (``maxlen_spec``) (Verina advanced_24: longest increasing subsequence)
        if "foldl max 0" in stmt and "length" in stmt:
            recs = [f"{post}.{r}" for r in re.findall(r"let rec (\w+)", definition[1].split("\ndef ", 1)[0])] \
                if len(definition) > 1 else []
            rec_simp = ", ".join(recs)
            # the induction is over a fresh list: hypotheses about the input (a `cases` on its length, gpt-oss-120b
            # Verina advanced_24) would otherwise weaken the induction hypothesis
            member = "".join(f"| (simp only [List.mem_filter]; refine ⟨?_, by simp [{rec_simp}]⟩; "
                             f"generalize hgen : {v} = l; clear hgen; induction l <;> simp_all [{rec_simp}]) "
                             for v, typ in _binder_types(obligation.binders)
                             if typ.startswith("List") and recs)
            tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only); {NORMALIZE}"
                           "(try simp only [Nat.cast_inj, Nat.cast_le]); "
                           "(first | refine Refine.maxlen_spec _ ?_ | refine Refine.maxlen_spec_int _ ?_); "
                           f"first | (simp; done) {member}")
        # the same with the maximum written `max(l)` (``max?.get!``, folded from 0 for naturals) in the second case of a
        # postcondition `(empty and result = 0) or (not empty and ...)`, the specification mapping each list to the counts
        # of its elements first (``filter_all_count_map_length``) (gpt-oss-120b, Verina advanced_29)
        if "max?.get!" in obligation.statement and "length" in stmt:
            tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only)\n"
                           "  (try simp only [Refine.max_get_eq_foldl_zero_nat, Refine.filter_all_count_map_length] at *)\n"
                           "  (try (right; refine ⟨‹_›, ?_⟩))\n"
                           "  refine Refine.maxlen_spec _ ?_\n"
                           "  first | (simp; done) | (simp <;> wit_search)")
        # the largest of a list holding 0 (``foldl max 0``), against a postcondition "the list contains the result and the
        # result bounds all" (``foldl_max_zero_contains_all_*``); 0 is the length of the empty subsequence, kept by the fold
        # that builds them (``nil_mem_foldl_append_map``) (gpt-oss-120b, Verina advanced_4, 2026-11-16)
        post_text = definition[1].split("\ndef ", 1)[0] if len(definition) > 1 else ""
        if obligation.kind == "term" and "foldl max 0" in stmt and ".contains result" in post_text:
            tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only)\n"
                           "  (try simp only [Refine.foldl_ite_gt_eq_max])\n"
                           "  first | apply Refine.foldl_max_zero_contains_all_int | apply Refine.foldl_max_zero_contains_all_nat\n"
                           "  simp only [List.mem_map, List.mem_filter]\n"
                           "  first | (simp; done) | (refine ⟨[], ⟨⟨[], ?_, rfl⟩, by simp⟩, by simp⟩; "
                           "(try rw [← Array.foldl_toList]); exact Refine.nil_mem_foldl_append_map _ _ (by simp)) "
                           "| (refine ⟨[], ⟨?_, by simp⟩, by simp⟩; (try rw [← Array.foldl_toList]); "
                           "exact Refine.nil_mem_foldl_append_map _ _ (by simp))")
        # the same in the case "the list is not empty" (a hypothesis ``¬ (L.length = 0)``), the maximum written
        # ``L.foldl max L[0]!`` or ``max(L)`` (``max?.get!``): a member bounding all (``foldl_max_seed_spec``)
        if (obligation.kind == "term" and "¬" in obligation.binders and "→ result ∈" in post_text and ".all" in post_text
                and (".foldl" in obligation.statement or ".max?.get!" in obligation.statement)):
            tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only at *)\n"
                           "  (try simp only [Refine.foldl_ite_gt_eq_max, Refine.max_get_eq_foldl_int] at *)\n"
                           "  refine ⟨fun h => absurd h ‹_›, fun hpos => Refine.foldl_max_seed_spec _ _ ?_⟩\n"
                           "  first | (obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_pos hpos; rw [ht]; simp) "
                           "| (apply List.getElem!_mem; omega) | simp_all")
        # a slice of a string, `s[:i]` read as ``String.mk (s.toList.take i)`` (``lspec_syntax._str_slice``): as
        # ``String.ofList`` the simp set knows it (`take 0` is "", `take` past the end is `s`); the task's functions
        # unfolded on literal arguments (``decodeRLE [] = ""``; gpt-oss-120b, Verina advanced_67, 2026-11-18)
        both = obligation.binders + " " + obligation.statement
        if re.search(r"String\.mk \(+\w+\.toList\.(?:take|drop)", both):
            helpers = [n for n in re.findall(r"^def (\w+)", self.task.prelude, re.M) if n not in (post, pre)]
            tactics.append(f"(try unfold {post} {pre} at *); simp_all [Refine.string_mk_eq_ofList, String.ofList_toList, "
                           "String.length_toList, List.take_of_length_le"
                           + "".join(", " + h for h in helpers)
                           + "] <;> first | assumption | (intros; simp_all) | aesop")
        # a precondition "not pairwise" (`¬ List.Pairwise R l`: some pair fails `R`, two-sum's "a pair sums to target")
        # gives the pair's indices a < b < len (``not_pairwise_idx``): with "no pair starts before i" they bound a search
        # loop's i, which its variant `len - i` needs (gpt-oss-120b, Verina basic_102, 2026-11-19)
        pre_def = re.search(rf"^def {re.escape(pre)}\b.*?(?=^\S|\Z)", self.task.prelude, re.M | re.S) if pre else None
        if pre_def and "¬ List.Pairwise" in pre_def.group(0) and pre in obligation.binders:
            tactics.append(f"(try unfold {pre} at *); (try casesm* _ ∧ _)\n"
                           "  obtain ⟨a_pw, b_pw, hab_pw, hb_pw, hR_pw⟩ := Refine.not_pairwise_idx (by assumption)\n"
                           "  (try simp only [Array.length_toList, not_not, Array.getElem!_toList] at hb_pw hR_pw)\n"
                           "  grind")
        # "the first of 0..len(l) not in l", with a duplicate-free l: n distinct numbers in 0..n miss exactly one
        # (``nodup_bounded_missing``), and the filter's head is a missing one (``headD_filter_spec``; gpt-oss-120b,
        # Verina advanced_54, 2026-11-19)
        if pre_def and "List.Nodup" in pre_def.group(0):
            for m in re.finditer(r"\(List\.range \((\w+)\.length \+ 1\)\)\.filter \(fun (\w+) => ¬\s*\(?\2 ∈ \1\)?\)\)"
                                 r"\.headD (\w+)", obligation.statement):
                lv, xv, dv = m.groups()
                tactics.append(f"(try unfold {post} at *); (try unfold {pre} at *); (try casesm* _ ∧ _)\n"
                               f"  obtain ⟨m_mi, hm1_mi, hm2_mi, hm3_mi⟩ := Refine.nodup_bounded_missing {lv} (by simp_all) "
                               "(by assumption)\n"
                               f"  obtain ⟨hr1_mi, hr2_mi⟩ := Refine.headD_filter_spec (List.range ({lv}.length + 1)) "
                               f"(fun {xv} => ¬ ({xv} ∈ {lv})) {dv} ⟨m_mi, by simp; omega, by simpa using hm2_mi⟩\n"
                               "  simp only [List.mem_range, decide_eq_true_eq] at hr1_mi hr2_mi\n"
                               "  (try dsimp only); (try and_intros) <;> grind")
                break
        # the first of the brute-force pairs, `(range(n).flat_map(lambda i: range(i+1, n).filter(...).map(lambda j: (i,
        # j)))).head?`: `none` when no pair passes, else the lexicographically least pair (``pairs_head?_none/_some``),
        # in the index form the two-sum lemmas turn into the postcondition's (gpt-oss-120b, Verina advanced_79, 2026-11-19)
        # The filter may also come after the flat_map (`flat_map(... .map(lambda j: (i, j))).filter(p)`, gpt-oss-120b,
        # advanced_79, 2026-11-19): `filter_flatMap`, `filter_map` move it inside first.
        if (obligation.kind == "term" and ").head?" in obligation.statement
                and re.search(r"\.flatMap \(fun (\w+) => \(+List\.range' \(\1 \+ 1\)", obligation.statement)):
            tactics.append("(try simp only [List.filter_flatMap, List.filter_map])\n"
                           f"  unfold {post}; (try unfold {pre} at *); split\n"
                           "  · rename_i heq_pr\n"
                           "    have hn_pr := Refine.pairs_head?_none heq_pr\n"
                           "    simp only [Function.comp_apply, decide_eq_false_iff_not] at hn_pr\n"
                           "    first | exact Refine.ts_pairwise_none _ _ hn_pr | grind\n"
                           "  · rename_i a_pr b_pr heq_pr\n"
                           "    obtain ⟨h1_pr, h2_pr, h3_pr, h4_pr, h5_pr⟩ := Refine.pairs_head?_some heq_pr\n"
                           "    simp only [Function.comp_apply, decide_eq_true_eq, decide_eq_false_iff_not] at h3_pr h4_pr h5_pr\n"
                           "    first | exact ⟨h1_pr, h2_pr, h3_pr, Refine.ts_lex_all _ _ _ _ h2_pr h4_pr h5_pr⟩ | grind")
        # pigeonhole: hypotheses "every k < i is in l" and "i is in l" give i < l.length (``lt_length_of_forall_lt_mem``),
        # which the variant `len(l) - i` of "count up while i is in l" needs (gpt-oss-120b, Verina advanced_73, 2026-11-17)
        # The fact may be a hypothesis of its own or a conjunct of the invariant (`i ≤ len(l) and forall k < i: k in l`,
        # gpt-oss-120b, Verina advanced_73, 2026-11-18), written `∀ (k : Nat), (k < i) → ...` or `∀ k < i, ...`.
        hyps = _hypotheses(obligation.binders)
        seen_pg = set()
        for hk, htyp in hyps:
            for m in re.finditer(r"∀ (?:\((\w+) : (?:Nat|ℕ)\), \(?\1 < (\w+)\)? →|(\w+) < (\w+),) \(?(?:\1|\3) ∈ (\w+)\)?",
                                 htyp):
                iv, lv = m.group(2) or m.group(4), m.group(5)
                for hg, gtyp in hyps:
                    if gtyp.strip().strip("()").strip() != f"{iv} ∈ {lv}" or (hk, hg) in seen_pg:
                        continue
                    seen_pg.add((hk, hg))
                    tactics.append(f"have hall_pg : ∀ k, k < {iv} → k ∈ {lv} := by first | exact {hk} | exact {hk}.1 "
                                   f"| exact {hk}.2 | exact {hk}.2.1 | exact {hk}.2.2 | exact {hk}.1.2 | exact {hk}.2.2.1 "
                                   f"| exact {hk}.2.2.2 | (intro k hk; simp_all)\n"
                                   f"  have hlt_pg := Refine.lt_length_of_forall_lt_mem _ _ hall_pg {hg}; (try dsimp only)\n"
                                   "  (try and_intros) <;> first | omega | (intro k hk; "
                                   "rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h <;> "
                                   f"first | exact hall_pg k h | exact h ▸ {hg}) | grind")
        # "0 when the list is empty, else its maximum" folded from its first element, against a postcondition "empty -> 0,
        # else a member bounding all" (``max_or_zero_spec``; gpt-oss-120b, Verina advanced_44, 2026-11-16)
        if obligation.kind == "term" and re.search(r"if (\w+)\.length = 0 then 0 else \1\.foldl", obligation.statement):
            tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only); "
                           "(try simp only [Refine.foldl_ite_gt_eq_max]); exact Refine.max_or_zero_spec _")
        # postconditions `(l = [] ∧ result = 0) ∨ (l ≠ [] ∧ <the longest of the subarrays drop/take>)` (gpt-oss-120b, Verina
        # advanced_29, 2026-11-16): the brute-force maximum with no case on `l = []`, split here; and `len(l)` once every
        # element passes the filter (the whole list is the longest)
        post_body = definition[1].split("\ndef ", 1)[0] if len(definition) > 1 else ""
        for lv, ltyp in _binder_types(obligation.binders):
            if not (ltyp.startswith("List") and f"{lv} = []" in post_body and "∨" in post_body):
                continue
            if "foldl max 0" in stmt and "length" in stmt:
                tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only)\n"
                               "  (try simp only [Refine.foldl_ite_gt_eq_max, Refine.max_get_eq_foldl_zero_nat, "
                               "Refine.filter_all_count_map_length] at *)\n"
                               f"  rcases eq_or_ne {lv} [] with hn | hn\n"
                               "  · left; subst hn; exact ⟨rfl, by first | rfl | decide | simp⟩\n"
                               "  · right; refine ⟨hn, ?_⟩\n"
                               "    refine Refine.maxlen_spec _ ?_\n"
                               "    first | (simp; done) | (simp <;> wit_search)")
            if f"({lv}.length) h_precond" in obligation.statement and ".drop" in post_body and ".take" in post_body:
                tactics.append(f"unfold {post}; (try unfold {pre} at *); (try dsimp only)\n"
                               "  right\n"
                               "  refine ⟨fun h => ‹¬ _› (by simp [h]), ?_, ?_⟩\n"
                               "  · simp only [List.any_eq_true, List.mem_filter, List.mem_map, List.mem_flatMap, "
                               "List.mem_range, List.all_eq_true, decide_eq_true_eq]\n"
                               f"    refine ⟨{lv}.map (fun x => {lv}.count x), ⟨⟨{lv}, ⟨0, by omega, {lv}.length, by omega, "
                               "by simp⟩, rfl⟩, ?_⟩, by simp⟩\n"
                               "    simp only [List.mem_map]; rintro _ ⟨x, hx, rfl⟩; simp_all\n"
                               "  · simp only [List.all_eq_true, List.mem_filter, List.mem_map, List.mem_flatMap, "
                               "List.mem_range, decide_eq_true_eq]\n"
                               "    first | grind | (intro a ha; obtain ⟨⟨b, ⟨s, hs, l, hl, rfl⟩, rfl⟩, -⟩ := ha; "
                               "(try simp) <;> omega)")
        # a search that stops at the first ``r`` where a property holds (the invariant: no ``r' < r`` has it; the guard:
        # ``r < bound ∧ ¬ P r``): on exit ``P r`` holds, at the bound by the precondition (``take`` of the whole list); a
        # positive ``r`` is minimal by the invariant, ``r = 0`` leaves a target range empty (Verina advanced_52)
        if obligation.kind == "exit":
            guard = _exit_guard(obligation.binders)
            result = re.search(rf"{re.escape(post)} .*\((\w+)\) h_precond\s*$", obligation.statement)
            if guard and result:
                g, a, b = guard
                r = result.group(1)
                nats = "".join(f"| (cases {v} with | zero => rfl | succ {v} => exfalso; simp only [List.take_zero, "
                               f"List.all_eq_true, List.elem_nil] at hB; exact absurd (hB 1 (by simp)) (by simp)) "
                               for v, typ in _binder_types(obligation.binders) if typ in ("Nat", "ℕ") and v != r)
                tactics.append(f"unfold {post}; (try unfold {pre} at h_precond); (try dsimp only at *); "
                               f"have hB : {b} := by\n"
                               f"    by_cases hA : {a}\n"
                               f"    · exact Classical.byContradiction (fun hc => {g} ⟨hA, hc⟩)\n"
                               "    · first | (rw [List.take_of_length_le (by simp; omega)]; simp only [List.all_eq_true, "
                               "List.elem_eq_mem, decide_eq_true_eq, List.mem_reverse] at h_precond ⊢; first | exact h_precond "
                               "| grind) | grind\n"
                               f"  (try casesm* _ ∧ _); refine ⟨hB, ?_⟩; split\n"
                               "  · first | (apply ‹∀ _, _ < _ → _›; omega) | grind\n"
                               f"  · rw [show {r} = 0 by omega] at hB; first | rfl | (simp_all; done) {nats}")
        libeq_all = [h.name for h in self.helpers if h.name.startswith("auto_libeq_")]
        libeq_simp = "".join(f"{n}, " for n in libeq_all)
        pre_text = self.task.prelude.split(f"def {pre}", 1)
        pre_text = pre_text[1].split("\ndef ", 1)[0] if len(pre_text) > 1 else ""
        lists = [v for v, typ in _binder_types(obligation.binders) if typ.startswith("List")]
        # the one element occurring once, found by ``find?``, when the precondition says the list of counts has exactly
        # one 1 and every count is 1 or 2: it is unique (``count_one_unique``), so every other element occurs twice, and
        # it exists (``count_one_exists``) (Verina advanced_1: the single number)
        # ... the result named by a hypothesis "it occurs once" (a ``bind`` or ``cases``, not ``find?``): the same facts
        # (gpt-oss-120b, Verina advanced_1)
        named = re.search(rf"{re.escape(post)} (?:\w+ )+\(?(\w+)\)? h_precond\s*$", obligation.statement)
        if ".count 1" in pre_text and named and "find?" not in stmt:
            r = named.group(1)
            l = lists[0] if lists else "_"
            tactics.append(
                f"unfold {post}; unfold {pre} at h_precond; (try dsimp only at *); "
                f"(try simp only [{libeq_simp}Refine.filter_eq_length_count] at *)\n"
                "  obtain ⟨hall, hone⟩ := h_precond\n"
                "  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp, "
                "forall_apply_eq_imp_iff₂] at hall\n"
                "  (try casesm* _ ∧ _)\n"
                f"  (repeat' apply And.intro) <;> first | assumption "
                f"| exact List.length_pos_of_mem (List.count_pos_iff.mp (show 0 < {l}.count {r} by omega)) "
                f"| (intro x hx; by_cases hxr : x = {r}; exact Or.inl hxr; right; rcases hall x hx with h1 | h2; "
                "exact absurd (Refine.count_one_unique _ hone _ _ h1 ‹_›) hxr; exact h2)")
        if "find?" in stmt and "getD" in stmt and ".count 1" in pre_text:
            tactics.append(
                f"unfold {post}; unfold {pre} at h_precond; (try dsimp only at *); "
                f"(try simp only [{libeq_simp}Refine.filter_eq_length_count] at *)\n"
                "  obtain ⟨hall, hone⟩ := h_precond\n"
                "  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp, "
                "forall_apply_eq_imp_iff₂] at hall\n"
                "  unfold Option.getD; split\n"
                "  · rename_i r hf\n"
                "    have hfs := List.find?_some hf\n"
                "    have hfm := List.mem_of_find?_eq_some hf\n"
                "    simp only [decide_eq_true_eq] at hfs\n"
                "    (repeat' apply And.intro) <;> first | exact List.length_pos_of_mem hfm | exact hfs | (intro x hx; "
                "by_cases hxr : x = r; exact Or.inl hxr; right; rcases hall x hx with h1 | h2; "
                "exact absurd (Refine.count_one_unique _ hone _ _ h1 hfs) hxr; exact h2)\n"
                "  · rename_i hf; exfalso; rw [List.find?_eq_none] at hf\n"
                "    obtain ⟨x, hx, hc⟩ := Refine.count_one_exists _ hone\n"
                "    exact absurd hc (by simpa using hf x hx)")
        # the element minimising a key among those with a property, ``match l.filter p with | [] => none | b :: t =>
        # some ((b :: t).foldl argmin b)``: none, nothing has the property (no duplicates: ``nodup_iff_count_le_one``);
        # some, the fold's facts (``foldl_argmin_facts``) for the members of the filter (Verina advanced_12: the first
        # duplicate, by the index of its second occurrence)
        argmin = re.search(r"fun (\w+) (\w+) => if \((.+?) \2\) < \((.+?) \1\) then \2 else \1", obligation.statement)
        if argmin and argmin.group(3) == argmin.group(4) and "match" in obligation.statement and lists:
            key, l = argmin.group(3), lists[0]
            tactics.append(
                "split\n"
                f"  · rename_i hF; unfold {post}; rw [List.filter_eq_nil_iff] at hF; rw [List.nodup_iff_count_le_one]\n"
                f"    intro a; by_cases ha : a ∈ {l}\n"
                "    · have := hF a ha; simp at this; omega\n"
                "    · simp [List.count_eq_zero_of_not_mem ha]\n"
                f"  · rename_i b t hF; unfold {post}\n"
                f"    obtain ⟨h1, h2⟩ := Refine.foldl_argmin_facts ({key}) (b :: t) b\n"
                f"    have hsub : ∀ z, z ∈ b :: t ↔ z ∈ {l} ∧ {l}.count z > 1 := by intro z; rw [← hF]; simp\n"
                "    refine ⟨((hsub _).mp (by simp only [List.mem_cons] at h1 ⊢; tauto)).2, ?_⟩\n"
                "    simp only [List.all_eq_true, decide_eq_true_eq]; intro y hy\n"
                f"    by_cases hc : {l}.count y = 1\n"
                "    · exact Or.inl hc\n"
                f"    · right; apply h2; have : {l}.count y > 1 := by have := List.count_pos_iff.mpr hy; omega\n"
                "      exact List.mem_cons_of_mem _ ((hsub y).mpr ⟨hy, this⟩)")
        # a list split by a predicate and its negation, ``l.filter p ++ l.filter q`` (Verina advanced_56: move the zeroes
        # to the end): the kept order is a sublist, the tail after ``dropWhile p`` is the ``q`` part, counts and lengths add
        if "++" in obligation.statement and obligation.statement.count(".filter") >= 2 and lists:
            tactics.append(
                f"unfold {post}; (try simp only [{', '.join(libeq_all) or 'List.length_append'}] at *)\n"
                "  (repeat' apply And.intro) <;> first\n"
                "    | exact List.sublist_append_left _ _\n"
                "    | (rw [List.dropWhile_append_of_pos]; (simp only [List.all_eq_true, decide_eq_true_eq]; intro x hx; "
                "have := (List.dropWhile_sublist _).subset hx; simpa using (List.mem_filter.mp this).2); "
                "(intro a ha; simpa using (List.mem_filter.mp ha).2))\n"
                "    | (rw [List.count_append]; (conv_rhs => rw [List.count_eq_zero.mpr (by simp), List.count_filter (by simp)]); "
                "simp)\n"
                "    | (simp [List.count_append, List.count_filter]; done)\n"
                "    | (simp only [List.length_append]; grind [List.length_eq_length_filter_add])")
        # the first ``k`` of the distinct elements sorted by a key, descending (Verina advanced_76: the k most frequent):
        # distinct (``nodup_eraseDups'``), members of the input, every left-out element's key at most every kept one's
        # (``take_desc_cover``), ordered by the key (``pairwise_mergeSort_key_ge_nat``, indices for ``zipIdx``)
        sortkey = re.search(r"(\w+)\.eraseDups\.mergeSort \(fun (\w+) (\w+) => decide \(\((.+?) \3\) ≤ \((.+?) \2\)\)\)",
                            obligation.statement)
        if sortkey and sortkey.group(4) == sortkey.group(5) and ".take" in obligation.statement:
            l, key = sortkey.group(1), sortkey.group(4)
            takek = re.search(r"\.take (\w+)", obligation.statement)
            takek = takek.group(1) if takek else "_"
            srt = f"{l}.eraseDups.mergeSort (fun x y => decide (({key} y) ≤ ({key} x)))"
            tactics.append(
                f"unfold {post}; (try unfold {pre} at h_precond)\n"
                f"  have hS := Refine.pairwise_mergeSort_key_ge_nat (fun z => {key} z) {l}.eraseDups\n"
                f"  have hnd : {l}.eraseDups.Nodup := Refine.nodup_eraseDups' {l}\n"
                f"  have hmem : ∀ x, x ∈ {srt} ↔ x ∈ {l} := fun x => by rw [Refine.mem_mergeSort']; exact List.mem_eraseDups\n"
                "  (repeat' apply And.intro) <;> first\n"
                "    | (simp only [List.length_take, List.length_mergeSort]; omega)\n"
                "    | (simp only [List.all_eq_true, decide_eq_true_eq]; intro x hx; exact (hmem x).mp (List.mem_of_mem_take hx))\n"
                "    | exact ((List.mergeSort_perm _ _).nodup_iff.mpr hnd).sublist (List.take_sublist _ _)\n"
                "    | (simp only [List.all_eq_true, decide_eq_true_eq]; intro x hx y hy\n"
                "       exact Refine.take_desc_cover _ _ hS _ x y hx ((hmem y).mpr hy))\n"
                "    | (rw [Refine.pairwise_zipIdx_iff]; intro i j hij hj; dsimp only; intro _\n"
                f"       have hP := hS.sublist (List.take_sublist {takek} _)\n"
                "       rw [List.pairwise_iff_getElem] at hP\n"
                "       have := hP i j (by omega) hj hij\n"
                "       rw [getElem!_pos _ i (by omega), getElem!_pos _ j hj]; exact this)")
        # ... the same search returning ``if A then r else -1`` (the guard ``A ∧ ¬ P r``): inside the bound ``P r`` holds and
        # no earlier start has it (the invariant), at the bound none has (Verina advanced_8: the gas-station start)
        if obligation.kind == "exit":
            guard = _exit_guard(obligation.binders)
            if guard and f"(if {guard[1]} then" in obligation.statement:
                g, a, b = guard
                prior = ("(simp only [List.all_eq_true, List.mem_range, Int.toNat_natCast]; intro k hk; "
                         "have := ‹∀ _, _ < _ → _› k (by omega); simpa using this)")
                tactics.append(
                    f"unfold {post}; (try unfold {pre} at h_precond); (try dsimp only); (try casesm* _ ∧ _)\n"
                    f"  by_cases hA : {a}\n"
                    f"  · have hB := Classical.byContradiction (fun hc => {g} ⟨hA, hc⟩)\n"
                    "    simp only [hA, if_true]\n"
                    "    (repeat' (first | apply And.intro | intro)) <;> first | omega | (simpa using hB) | "
                    f"{prior} | grind\n"
                    "  · simp only [hA, if_false]\n"
                    f"    (repeat' (first | apply And.intro | intro)) <;> first | omega | {prior} | grind")
        # "some pair of members is related" computed as ``l.any (fun x => l.any (fun y => R x y))``, against a spec "pairwise
        # unrelated → false, some pair related → true": a related pair contradicts ``Pairwise`` when ``R`` is symmetric
        # and irreflexive, both by unfolding ``R`` to arithmetic (Verina advanced_13: intersecting chords)
        pairany = re.search(r"\.any \(fun (\w+) => \w+\.any \(fun (\w+) => ([\w.]+) \1 \2\)\)", obligation.statement)
        if pairany and "Pairwise" in (definition[1] if len(definition) > 1 else ""):
            rel = pairany.group(3)
            unf = f"simp only [{rel}, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, " \
                  "Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]"
            tactics.append(
                f"unfold {post}; (try dsimp only)\n"
                "  refine ⟨?_, id⟩\n"
                "  intro hP hR\n"
                "  simp only [List.any_eq_true] at hR\n"
                "  obtain ⟨x, hx, y, hy, hxy⟩ := hR\n"
                f"  have hsym : Std.Symm (fun x y => (!{rel} x y) = true) := ⟨fun a b h => by {unf} at *; omega⟩\n"
                "  by_cases he : x = y\n"
                f"  · subst he; {unf} at hxy; omega\n"
                "  · have := hP.forall hx hy he; simp [hxy] at this")
        # a sum kept by the postcondition's own ``let rec f (i : Nat) (acc : Int)`` (``if i >= n then acc else f (i + 1)
        # (acc + w i)``) of terms ``max 0 _``: it is never negative, by induction on ``n - i`` (Verina advanced_62: trapped
        # rain water)
        body = definition[1].split("\ndef ", 1)[0] if len(definition) > 1 else ""
        for rec, bound in re.findall(r"let rec (\w+) \(i : Nat\) \(acc : Int\) : Int :=\s*if i >= (\S+) then acc", body):
            if f"{post}.{rec}" in obligation.statement and "max 0" in obligation.statement:
                f = f"{post}.{rec}"
                args = re.search(rf"{re.escape(f)} (\w+) ", obligation.statement)
                pre_args = f"{args.group(1)} " if args and args.group(1) not in ("i", "acc") and "(" not in args.group(1) else ""
                tactics.append(
                    f"unfold {post}\n"
                    f"  have key : ∀ (W : Nat → Int), (∀ i, W i ≥ 0) → ∀ n i (acc : Int), {bound} - i = n → acc ≥ 0 →\n"
                    f"      {f} {pre_args}W i acc ≥ 0 := by\n"
                    "    intro W hW n; induction n with\n"
                    f"    | zero => intro i acc h hacc; unfold {f}; rw [if_pos (by omega)]; exact hacc\n"
                    "    | succ n ih =>\n"
                    f"      intro i acc h hacc; unfold {f}; split\n"
                    "      · exact hacc\n"
                    "      · exact ih (i + 1) _ (by omega) (by have := hW i; omega)\n"
                    "  (repeat' apply And.intro) <;> (try split) <;> first | omega | rfl | (simp_all; done) "
                    "| exact key _ (fun i => le_max_left _ _) _ 0 0 rfl (le_refl _)")
        # a number written back as its digits, ``if n = 0 then [0] else Nat.digits 10 n``, the inputs read by the task's
        # digit fold (= ``Nat.ofDigits 10``, ``_library_equations``): the digits read back to ``n``, are below 10, the last
        # is not 0; at 0, an input whose value is 0 and whose last digit is not 0 cannot exist (Verina advanced_5)
        if "Nat.digits 10" in obligation.statement and libeq_all:
            zero = "".join(f"| (rcases ‹_ ∨ {v} = [0]› with h | h; (exfalso; exact h (Refine.ofDigits_eq_zero_all 10 {v} "
                           f"(by norm_num) (by omega) _ (Refine.getLast_bang_mem {v} (List.ne_nil_of_length_pos ‹{v}.length > 0›)))); "
                           "exact h) " for v in lists)
            tactics.append(
                f"unfold {post}; unfold {pre} at h_precond; (try simp only [{', '.join(libeq_all)}] at *); "
                "(try casesm* _ ∧ _)\n"
                "  split\n"
                "  · rename_i hs\n"
                "    (repeat' (first | apply And.intro | apply Or.inr)) <;> first | rfl | (simp [Nat.ofDigits]; omega) "
                f"| (simp; done) {zero}\n"
                "  · rename_i hs\n"
                "    (repeat' apply And.intro) <;> first | exact Nat.ofDigits_digits 10 _ "
                "| (intro d hd; exact Nat.digits_lt_base (by norm_num) hd) "
                "| exact Or.inl (Refine.digits_getLast_bang_ne_zero 10 _ (by norm_num) hs)")
        # a polynomial with Nat subtractions in a loop invariant (``7 + 24 i³ - 12 i² - 14 i``): each subtraction never
        # truncates (proved for every k, inner ones first, by cases on k and nlinarith), instantiated at the loop
        # variable and its successor; then ``zify`` with those facts turns the step into an Int identity for nlinarith
        # (Verina basic_43: the sum of fourth powers of odd numbers)
        subs = _nat_subtractions(obligation.binders + " " + obligation.statement) if obligation.kind != "exit" else []
        nat_vars = [v for v, typ in _binder_types(obligation.binders) if typ in ("Nat", "ℕ")]
        loop_vars = [v for v in nat_vars if any(re.search(rf"\b{v}\b", l + r) for l, r in subs)]
        if subs and "^" in obligation.statement and len(loop_vars) == 1 and len(subs) <= 4:
            v = loop_vars[0]
            lines, facts = [], []
            for k, (l, r) in enumerate(subs):
                lk, rk = (re.sub(rf"\b{v}\b", "k", x) for x in (l, r))
                prev = "".join(f"have p{j} := nsub{j} k; " for j in range(k))
                zprev = ", ".join(f"p{j}" for j in range(k))
                zprev = f" [{zprev}]" if zprev else ""
                hints = ("sq_nonneg ((k : Int)), sq_nonneg ((k : Int) + 1), mul_nonneg (Int.natCast_nonneg k) "
                         "(sq_nonneg ((k : Int)))")
                lines.append(f"  have nsub{k} : ∀ k : Nat, {rk} ≤ {lk} := fun k => by first | omega "
                             f"| ({prev}rcases k with _ | k <;> [simp; (first | nlinarith [sq_nonneg k, pow_pos (Nat.succ_pos k) 3] "
                             f"| (zify{zprev}; push_cast; nlinarith [{hints}]) | (zify{zprev} at *; push_cast at *; "
                             f"nlinarith [{hints}]))])")
                facts += [f"b{k}", f"c{k}"]
                lines.append(f"  have b{k} := nsub{k} {v}; have c{k} := nsub{k} ({v} + 1)")
            tactics.append("(try beta_reduce); (try simp only [] at *); (try casesm* _ ∧ _)\n" + "\n".join(lines) + "\n"
                           f"  (repeat' apply And.intro) <;> first | omega | (zify [{', '.join(facts)}] at *; push_cast at *; "
                           "nlinarith)")
        # a search step: the invariant "no ``r' < r`` has the property" extends to ``r + 1`` by the guard ``¬ P r``
        # (Verina advanced_52, advanced_8: the loop's step)
        if obligation.kind != "exit" and re.search(r"∀ ([\w']+), \(\1 < \w+\) →", obligation.statement):
            tactics.append("(try beta_reduce); (try casesm* _ ∧ _); (repeat' (first | apply And.intro | intro)) <;> first "
                           "| omega | (rcases Nat.lt_succ_iff_lt_or_eq.mp ‹_ < _ + 1› with h | h <;> "
                           "[solve_by_elim; (subst h; contradiction)])")
        # brute-force longest run (STREAK_TACTIC) and run-length-encoding exit (RLE_EXIT_TACTIC)
        if ".flatMap (fun s => (List.range" in obligation.statement and ".filter (fun L =>" in obligation.statement                 and "foldl max 0" in obligation.statement and "start = 0 ∨" in body and lists:
            tactics.append(STREAK_TACTIC.replace("{post}", post).replace("{l}", lists[0]))
        rle = re.search(r"\((h\d+i) : .*String\.mk \((\w+)\.toList\.take (\w+)\)\).*IsChain", obligation.binders)
        acc = re.search(r"\((\w+)\.reverse\) h_precond", obligation.statement)
        if obligation.kind == "exit" and rle and acc:
            tactics.append(RLE_EXIT_TACTIC.replace("{post}", post).replace("{hi}", rle.group(1)).replace("{s}", rle.group(2))
                           .replace("{i}", rle.group(3)).replace("{acc}", acc.group(1)))
        if ".findIdx? (fun x => x == val)" in obligation.statement and ".map (fun val =>" in obligation.statement                 and len(lists) >= 2:
            tactics.append(NEXT_GREATER_TACTIC.replace("{post}", post).replace("{pre}", pre).replace("{a}", lists[0])
                           .replace("{b}", lists[1]))
        # the maximum over indices, ``((List.range n).map f).foldl max 0``, against "∃ i < n, result = f i ∧ ∀ j < n,
        # f i ≥ f j": the maximum is attained (``argmax_spec``) (Verina advanced_38)
        am = re.search(r"\(\(List\.range ([^()]+?)\)\.map \(", obligation.statement)
        if am and "∃" in body:
            f_start = am.end() - 1
            f_end = _balanced(obligation.statement, f_start)
            if obligation.statement[f_end:].startswith(").foldl max 0"):
                n, f = am.group(1), obligation.statement[f_start:f_end]
                tactics.append(f"unfold {post}; (try unfold {pre} at h_precond)\n"
                               f"  obtain ⟨i, hi, he, hall⟩ := Refine.argmax_spec ({n}) {f} "
                               "(by first | exact h_precond | omega | (simp_all; omega))\n"
                               "  exact ⟨i, hi, he.symm, fun j hj => le_of_le_of_eq (hall j hj) he.symm⟩")
        # the shortest, then smallest, string of a list chosen by a ``toLex (length, s)`` argmin fold (``minlex_spec``)
        # (Verina advanced_71)
        if "toLex (" in obligation.statement and "match" in obligation.statement:
            tactics.append(f"unfold {post}; (try intros); (try dsimp only); exact Refine.minlex_spec _")
        if obligation.kind == "exit" and "def divideOut" in self.task.prelude and "def isUgly" in self.task.prelude                 and "2 ^ (n - 1)" in obligation.binders:
            tactics.append(UGLY_EXIT_TACTIC.replace("{post}", post).replace("{pre}", pre))
        # deduplication keeping first occurrences, the invariant "same members as the prefix, no duplicates, ordered by first
        # occurrence" (Verina basic_89): the step is ``dedup_step_int``; on exit the prefix is the whole list
        dd = re.search(r"\((h\d+i) : .*∀ x, \(?x ∈ (\w+)\)? ↔ \(?x ∈ (\w+)\.take (\w+)\)?.*Nodup.*Pairwise", obligation.binders)
        if dd:
            hinv, acc_v, s_v, i_v = dd.groups()
            if obligation.kind == "exit":
                tactics.append(
                    f"obtain ⟨hi, hmem, hnd, hpw⟩ := {hinv}\n"
                    f"  have hi' : {i_v} = {s_v}.length := by omega\n"
                    "  subst hi'\n"
                    f"  have ht : {s_v}.take {s_v}.length = {s_v} := List.take_of_length_le (le_refl _)\n"
                    "  rw [ht] at hmem\n"
                    f"  unfold {post}\n"
                    "  refine ⟨?_, ?_, ?_, ?_⟩\n"
                    "  · rw [List.all_eq_true]; intro a ha; simpa using (hmem a).mp ha\n"
                    "  · rw [List.all_eq_true]; intro a ha; simpa using (hmem a).mpr ha\n"
                    "  · rw [List.all_eq_true]; intro a ha; simpa using List.count_eq_one_of_mem hnd ha\n"
                    "  · refine hpw.imp ?_\n"
                    "    intro a b hab _\n"
                    "    exact hab")
            else:
                tactics.append("(try dsimp only); exact ⟨Refine.dedup_step_int _ _ _ ‹_› ‹_›, by omega⟩")
        if obligation.kind != "exit" and "def decodeRLE" in self.task.prelude and "IsChain" in obligation.binders:
            tactics.append(RLE_STEP_TACTIC)
        # ... the same with the relation written inline (``l.any (fun x => l.any (fun y => <arithmetic>))``): the
        # postcondition's own helper unfolded, symmetry and irreflexivity by arithmetic (gpt-oss-120b, Verina advanced_13)
        if (re.search(r"\.any \(fun (\w+) => \w+\.any \(fun (\w+) =>", obligation.statement)
                and "Pairwise" in (definition[1] if len(definition) > 1 else "")):
            recs_ = [f"{post}.{r}" for r in re.findall(r"let rec (\w+)", body)]
            unf = f"(try simp only [{', '.join(recs_)}]); " if recs_ else ""
            close = "first | omega | (simp_all; done) | (simp_all; omega)"
            tactics.append(
                f"unfold {post}; {unf}(try dsimp only)\n"
                "  refine ⟨?_, ?_⟩\n"
                "  · intro hP hR\n"
                "    simp only [List.any_eq_true, decide_eq_true_eq] at hR\n"
                "    obtain ⟨x, hx, y, hy, hxy⟩ := hR\n"
                "    by_cases he : x = y\n"
                f"    · subst he; {close}\n"
                f"    · have := @List.Pairwise.forall _ _ _ ⟨fun a b h => by {close}⟩ hP x hx y hy he; {close}\n"
                "  · intro h; simp only [List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true] at h ⊢; "
                "first | exact h | (obtain ⟨x, hx, y, hy, hxy⟩ := h; refine ⟨x, ?_, y, ?_, ?_⟩ <;> simp_all <;> omega) | grind")
        # the first position whose element already occurred (a hypothesis "i < n, l[i] ∈ l[:i], no j < i has that"), the
        # result ``some l[i]``, against a spec by the second occurrence (a task helper ``idxOf v + 1 + (drop ...).idxOf v``):
        # ``secondOcc_le``, ``secondOcc_spec`` (gpt-oss-120b, Verina advanced_12)
        second = re.search(r"(?m)^def (\w+) \((\w+) : List \w+\) \((\w+) : \w+\) : Nat :=\s*let (\w+) := \2\.idxOf \3\s*\4 \+ 1 \+ "
                           r"\(\2\.drop \(\4 \+ 1\)\)\.idxOf \3", self.task.prelude)
        first = re.search(r"\((h\d+) : \(*(\w+) < (\w+)\.length\)? ∧ .*∀ (\w+), \(?\4 < \2\)? →", obligation.binders)
        if second and first and re.search(rf"some \(?{re.escape(first.group(3))}\[{first.group(2)}\]!", obligation.statement):
            helper, (hname, iv, lv) = second.group(1), first.group(1, 2, 3)
            seg = f"{lv}.idxOf y + 1 + ({lv}.drop ({lv}.idxOf y + 1)).idxOf y"
            tactics.append(
                f"unfold {post}; (try dsimp only)\n"
                f"  obtain ⟨hi, hm, hmin⟩ := {hname}\n"
                f"  rw [getElem!_pos {lv} {iv} hi] at hm ⊢\n"
                f"  have hle := Refine.secondOcc_le {lv} {iv} hi hm\n"
                "  refine ⟨?_, ?_⟩\n"
                f"  · have h1 : ({lv}.take {iv}).count {lv}[{iv}] ≥ 1 := List.count_pos_iff.mpr hm\n"
                f"    have h2 : ({lv}.drop {iv}).count {lv}[{iv}] ≥ 1 := List.count_pos_iff.mpr "
                "(List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩)\n"
                f"    have := congrArg (List.count {lv}[{iv}]) (List.take_append_drop {iv} {lv}); "
                "rw [List.count_append] at this; omega\n"
                "  · simp only [List.all_eq_true, decide_eq_true_eq]; intro y hy\n"
                f"    by_cases hc : {lv}.count y = 1\n"
                "    · exact Or.inl hc\n"
                "    · right\n"
                f"      have hc2 : {lv}.count y ≥ 2 := by have := List.count_pos_iff.mpr hy; omega\n"
                f"      obtain ⟨hS, hSget, hSmem⟩ := Refine.secondOcc_spec {lv} y hc2\n"
                f"      unfold {helper}; (try dsimp only)\n"
                f"      have hge : {iv} ≤ {seg} := by\n"
                "        by_contra hlt\n"
                f"        apply hmin ({seg}) (by omega)\n"
                f"        rw [getElem!_pos {lv} _ hS]\n"
                "        rw [List.getElem?_eq_getElem hS] at hSget\n"
                "        simp only [Option.some.injEq] at hSget\n"
                "        rw [hSget]; exact hSmem\n"
                "      omega")
        # ``none`` when no position's element occurs before it: no duplicates (``nodup_of_not_mem_take``) (gpt-oss-120b,
        # Verina advanced_12)
        if re.search(r"none", obligation.statement) and "¬" in obligation.binders and ".take" in obligation.binders:
            tactics.append(f"unfold {post}; (try dsimp only); exact Refine.nodup_of_not_mem_take _ ‹_›")
        # a value known by a hypothesis to occur more than half the time (a `bind` or a `cases` on it): every other value
        # occurs at most half the time (Verina advanced_11 when the result is named, not found by ``find?``)
        if "filter" in stmt + self.task.prelude and "/ 2" in stmt + self.task.prelude:
            tactics.append(f"unfold {post}; (try simp only [{pre}] at h_precond); (try dsimp only); (try intros); "
                           "(repeat' (first | apply And.intro | intro)) <;> (try simp only [decide_eq_true_eq, "
                           "List.all_eq_true, not_lt, Bool.decide_or, Bool.or_eq_true] at *) <;> (try casesm* _ ∧ _) <;> "
                           "first | (exfalso; contradiction) | assumption | omega "
                           "| (right; exact ⟨‹_›, fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›⟩) "
                           "| (exact ⟨‹_›, fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›⟩) "
                           "| (exact fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›)")
        # an invariant "there is a k with ..." at the start: the witness 0 or 1, the task's functions evaluated
        # (gpt-oss-120b, Verina advanced_23: `exists k: pow(2, k) * m == n` with m = n holds for k = 0)
        if obligation.kind == "init" and "∃ (" in obligation.statement:
            defs = ", ".join(self._task_defs())
            with_defs = f" [{defs}]" if defs else ""
            tactics.append("(try beta_reduce); (try dsimp only); first " + "".join(
                f"| (refine ⟨{w}, ?_⟩; simp_all{with_defs}; done) | (refine ⟨{w}, ?_⟩; simp_all{with_defs} <;> omega) "
                for w in (0, 1)))
        # a loop halving an even number m (``m = n / 2^k``, the guard "m > 1 and m even"): on exit m is odd or 1, and
        # ``2^k * m`` is a power of two only when m = 1 (``pow2_mul_odd_int``); the task's own power function (``pow b e``,
        # recursive on e) is ``b ^ e`` (gpt-oss-120b, Verina advanced_23)
        power = re.search(r"def (\w+) \(\w+ : Int\) \(\w+ : Nat\) : Int :=", self.task.prelude)
        halved = re.search(r"\(\((\w+) % 2\) = 0\)", obligation.binders)
        if obligation.kind == "exit" and power and halved and f"{power.group(1)} 2" in obligation.binders:
            pw, m = power.group(1), halved.group(1)
            tactics.append(f"unfold {post}\n"
                           f"  have hp : ∀ e, {pw} 2 e = (2 : Int) ^ e := by\n"
                           "    intro e; induction e with\n"
                           "    | zero => rfl\n"
                           f"    | succ e ih => simp only [{pw}, ih, pow_succ]; ring\n"
                           "  simp only [hp] at *\n"
                           "  obtain ⟨k, hk, hm⟩ := ‹∃ _, _›\n"
                           f"  by_cases h : {m} = 1\n"
                           "  · subst h; simp only [decide_true, if_true]; exact ⟨k, by simpa using hk, by omega⟩\n"
                           "  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rintro ⟨x, hx, -⟩\n"
                           f"    have hodd : {m} % 2 ≠ 0 := by omega\n"
                           f"    exact h (Refine.pow2_mul_odd_int k x {m} hodd (hx.trans hk.symm))")
            # the same with the exponent a state variable (invariant ``2^i * m = n ∧ m > 0``, no ``∃``; advanced_23,
            # 2026-11-16)
            arg = re.search(rf"{re.escape(post)} (\w+)", obligation.statement)
            if arg:
                tactics.append(f"unfold {post}\n"
                               f"  have hp : ∀ e, {pw} 2 e = (2 : Int) ^ e := by\n"
                               "    intro e; induction e with\n"
                               "    | zero => rfl\n"
                               f"    | succ e ih => simp only [{pw}, ih, pow_succ]; ring\n"
                               "  simp only [hp] at *\n"
                               "  casesm* _ ∧ _\n"
                               f"  obtain ⟨k, hk⟩ : ∃ k : Nat, (2 : Int) ^ k * {m} = {arg.group(1)} := ⟨_, by assumption⟩\n"
                               "  have h2pos : (0 : Int) < 2 ^ k := by positivity\n"
                               f"  by_cases h : {m} = 1\n"
                               "  · subst h; simp only [decide_true, if_true]; exact ⟨k, by simpa using hk, by omega⟩\n"
                               "  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rintro ⟨x, hx, -⟩\n"
                               f"    have hodd : {m} % 2 ≠ 0 := by omega\n"
                               f"    exact h (Refine.pow2_mul_odd_int k x {m} hodd (hx.trans hk.symm))")
        # the same task, two more shapes (gpt-oss-120b, Verina advanced_23, 2026-11-16): a halving loop whose invariant is
        # "m is a power of two iff n is" (on exit m = 1, or m is odd or at most 1, so not a power of two unless 1); and the
        # bounded search ``(range (n + 1)).any (pow 2 x = n)``, a witness being below ``n`` (``x < 2 ^ x``)
        if power:
            pw = power.group(1)
            hp = (f"  have hp : ∀ e, {pw} 2 e = (2 : Int) ^ e := by\n"
                  "    intro e; induction e with\n"
                  "    | zero => rfl\n"
                  f"    | succ e ih => simp only [{pw}, ih, pow_succ]; ring\n"
                  "  simp only [hp] at *\n")
            beq = re.search(rf"{re.escape(post)} \w+ \((\w+) == 1\)", obligation.statement)
            iffs = [name for name, typ in _hypotheses(obligation.binders) if "↔" in typ]
            if obligation.kind == "exit" and beq and iffs and f"{pw} 2" in obligation.binders:
                m, hiff = beq.group(1), iffs[0]
                tactics.append(f"unfold {post}\n" + hp +
                               f"  by_cases h : {m} = 1\n"
                               "  · subst h; rw [if_pos (by simp)]\n"
                               f"    exact {hiff}.mp ⟨0, by simp, by norm_num⟩\n"
                               "  · rw [if_neg (by simp [h])]\n"
                               "    intro hex\n"
                               f"    obtain ⟨x, hx, hm⟩ := {hiff}.mpr hex\n"
                               "    cases x with\n"
                               "    | zero => simp at hx; omega\n"
                               "    | succ x =>\n"
                               "      have : (0 : Int) < 2 ^ x := by positivity\n"
                               "      rw [pow_succ] at hx; omega")
            arg = re.search(rf"{re.escape(post)} (\w+) ", obligation.statement)
            if (obligation.kind == "term" and arg and ".any" in obligation.statement and "List.range" in obligation.statement
                    and f"{pw} 2" in obligation.statement):
                n = arg.group(1)
                tactics.append(f"unfold {post}\n" + hp +
                               "  have hlt : ∀ x : Nat, x < 2 ^ x := fun x => by first | exact Nat.lt_two_pow_self "
                               "| exact Nat.lt_two_pow x | exact Nat.lt_pow_self (by norm_num)\n"
                               f"  by_cases hn : {n} ≤ 0\n"
                               "  · rw [if_neg (by simp [hn])]\n"
                               "    rintro ⟨x, -, hpos⟩; omega\n"
                               f"  · by_cases hex : ∃ x : Nat, (2 : Int) ^ x = {n} ∧ {n} > 0\n"
                               "    · rw [if_pos]\n"
                               "      · exact hex\n"
                               "      · simp [hn, List.any_eq_true]\n"
                               "        obtain ⟨x, hx, -⟩ := hex\n"
                               "        refine ⟨x, ?_, hx⟩\n"
                               "        have h1 := hlt x\n"
                               "        have hc : ((2 ^ x : Nat) : Int) = (2 : Int) ^ x := by push_cast; rfl\n"
                               "        omega\n"
                               "    · rw [if_neg]\n"
                               "      · exact hex\n"
                               "      · simp [hn, List.any_eq_true]\n"
                               "        intro x _ hx; exact hex ⟨x, hx, by omega⟩")
        # a loop over a list's indices that stopped at its end (``i ≤ l.length``, ``¬ i < l.length``): the loop variable is
        # the length, the invariant's cases are split, and a fact for every index below it is a fact for every member
        # (``forall_mem_iff_idx``); counting facts as above (gpt-oss-120b, Verina advanced_11: the invariant "no value seen
        # is a majority, or the candidate is one")
        ended = re.search(r"\(\w+ : ¬ \((\w+) < ([\w.]+)\.length\)\)", obligation.binders)
        if obligation.kind == "exit" and ended and "]!" in obligation.binders and "∨" in obligation.binders:
            iv, lv = ended.groups()
            tactics.append(f"unfold {post}; (try simp only [{pre}] at h_precond); (try dsimp only)\n"
                           f"  have hlen : {iv} = {lv}.length := by omega\n"
                           "  subst hlen\n"
                           "  casesm* _ ∧ _, _ ∨ _ <;> (repeat' (first | apply And.intro | intro)) <;> "
                           "(try simp only [List.all_eq_true, decide_eq_true_eq, Bool.decide_or, Bool.or_eq_true] at *) "
                           "<;> first | (exfalso; contradiction) | assumption | omega "
                           "| exact (Refine.forall_mem_iff_idx _ _).mpr ‹_› "
                           "| (left; exact (Refine.forall_mem_iff_idx _ _).mpr ‹_›) "
                           "| (right; exact ⟨‹_›, fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›⟩) "
                           "| (exact ⟨‹_›, fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›⟩) "
                           "| (exact fun _ _ => Refine.filter_le_half_or_eq _ _ _ ‹_›) | grind")
        # the precondition unfolded by name (``unfold post pre at *`` stops at the first name it cannot unfold), members of
        # arrays and lists as indices, the task's plain helpers unfolded, then grind (Verina basic_24: the precondition
        # has an even element, so a scan that stops at the first non-odd one stops inside the array)
        unfold_plain = f", {', '.join(plain)}" if plain else ""
        tactics.append(f"(try beta_reduce); (try unfold {post} at *); (try simp only [{pre}] at h_precond); "
                       "(try simp only [Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, "
                       f"Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx{unfold_plain}] at *); grind")
        # an index taken modulo the length (``(a % len).toNat``): it is in bounds when the list is not empty, so ``getD``
        # and ``[_]?`` at it are the element (Verina basic_39: rotate right)
        if "toNat" in obligation.statement and "%" in obligation.statement:
            tactics.append(f"unfold {post}; (try simp only [{pre}] at *); (repeat' (first | apply And.intro | intro)) <;> "
                           "simp_all [Refine.getD_emod, Refine.getElem?_emod]")
        # a result sorted with mergeSort: sorted (``pairwise_mergeSort_le_int``), without repeats when its input was
        # deduplicated, and membership through the sort, ``dedup``, ``++`` and ``filter`` (Verina basic_22: the sorted
        # symmetric difference of two arrays)
        if "mergeSort" in obligation.statement:
            tactics.append(f"unfold {post}; (try simp only [{pre}] at *); (try simp only [Refine.array_any_eq_iff_mem{unfold_plain}] at *); "
                           "(repeat' apply And.intro) <;> first | (simpa using Refine.pairwise_mergeSort_le_int _) "
                           "| (exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)) "
                           "| (simp only [Array.all_eq_true_iff_forall_mem, List.all_eq_true, List.mem_toArray, List.mem_mergeSort, "
                           "List.mem_dedup, List.mem_append, List.mem_filter]; intro x hx; simp only [Array.mem_def] at *; "
                           "(try split) <;> simp at hx ⊢ <;> tauto)")
        binders = _binder_types(obligation.binders)
        # an array result kept as ``acc.toList = <list>``: every array taken apart into its list, so the facts are about
        # lists (Verina basic_60: the exit of a filter loop, ``take i`` of the whole input is the input)
        arrays = [v for v, typ in binders if typ.startswith("Array")]
        if arrays and 0 < len(arrays) <= 3:
            parts = " <;> ".join(f"rcases {v} with ⟨{v}⟩" for v in arrays)
            tactics.append(through + f" <;> {parts} <;> simp_all <;> (try simp (disch := omega) only [List.take_of_length_le]) "
                           "<;> first | done | exact List.filter_sublist | rw [List.countP_eq_length_filter] | grind")
        # a loop with a Bool flag ("found"): split on the flag; found, the invariant's facts are the postcondition (with
        # ``ts_lex_all`` for "no earlier pair"), not found, no pair exists (``ts_pairwise_none``), or the precondition
        # says one does (``pairsum_exists_of_count``) (Verina advanced_78, 79: two-sum)
        flags = [v for v, typ in binders if typ == "Bool"]
        if flags and obligation.kind == "exit":
            tactics.append(f"(try unfold {post} at *); (try simp only [{pre}] at h_precond); (try dsimp only at *); "
                           f"(try intros); (try casesm* _ ∧ _); cases {flags[0]} <;> simp only [Bool.false_eq_true, "
                           "↓reduceIte, true_implies, false_implies, forall_const, if_true, if_false, Bool.true_eq_false, "
                           f"reduceCtorEq, and_true, not_and, not_lt] at * <;> (try simp only [{post}]) <;> "
                           "(try casesm* _ ∧ _) <;> first | (exact ⟨‹_›, ‹_›, ‹_›, Refine.ts_lex_all _ _ _ _ ‹_› ‹_› ‹_›⟩) "
                           "| (exact ⟨‹_›, by omega, ‹_›, ‹_›⟩) | (apply Refine.ts_pairwise_none; intro i2 j2 hij hj; grind) "
                           "| (exfalso; obtain ⟨i2, j2, h1, h2, h3⟩ := Refine.pairsum_exists_of_count _ _ ‹_›; grind)")
        # a loop step with a Bool flag: split the step's ``if``, case on the flag, then the invariant's facts for the
        # first ``i`` elements and the new one (Verina basic_40: second smallest, ``found`` once a larger value is seen)
        if flags and obligation.kind != "exit" and "if " in obligation.statement:
            tactics.append(f"(try beta_reduce); (try simp only [{pre}] at h_precond); (try casesm* _ ∧ _); (try split) <;> "
                           f"cases {flags[0]} <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_implies, "
                           "true_implies, forall_const, true_and, and_true, false_or, true_or, or_false, imp_false, not_true, "
                           "not_false_eq_true] at * <;> grind")
        # a search loop whose invariant is "found here, or not in the first i rows": on exit each side is one side of
        # the postcondition; not found, the loop ran to the end, so no row holds the key (``all_all_of_bang``)
        # (Verina basic_90: search in a sorted 2-D array)
        if obligation.kind == "exit" and "∨" in obligation.binders:
            tactics.append(f"unfold {post}; (try simp only [{pre}] at h_precond); (try dsimp only); (try casesm* _ ∧ _); "
                           "rcases ‹_ ∨ _› with h | h <;> [left; right] <;> (try casesm* _ ∧ _) <;> first "
                           "| (exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩) | (exact ⟨‹_›, ‹_›, ‹_›⟩) | (exact ⟨‹_›, ‹_›⟩) "
                           "| (refine ⟨‹_›, ‹_›, ?_⟩; apply Refine.all_all_of_bang _ _ _ _ ‹_›; omega) | grind")
        # a 2-D array whose precondition says every row has the same size (``Pairwise (·.size = ·.size)``): every row has
        # the size of row 0 (``rect_row_size``), then the result's ``if`` split (Verina basic_90: the inner loop's exit)
        if "Array (Array" in obligation.binders:
            tactics.append(f"(try beta_reduce); (try simp only [{pre}] at h_precond); (try casesm* _ ∧ _); "
                           "have hrect := Refine.rect_row_size _ ‹_›; (try split) <;> first | (left; grind) | (right; grind) | grind")
        # the result is the maximum of a brute-force list (``(range n).flatMap (fun i => (range m).map (f i))``,
        # ``foldl max 0``) and the spec quantifies over ``zipIdx``: indices for ``zipIdx``, the maximum named ``R`` with
        # its facts (an upper bound of every ``f i j``, and 0 or attained: ``foldl_max_pairs``), then each part
        # (Verina advanced_42: best stock profit)
        if ("foldl max 0" in obligation.statement or ".max?.get!" in obligation.statement) and "flatMap" in obligation.statement:
            tactics.append(f"unfold {post}; (try simp only [{pre}] at *); {NORMALIZE_ZERO}(try simp only [Refine.pairwise_zipIdx_iff, "
                           "Refine.zipIdx_all_iff, Refine.zipIdx_any_iff, decide_eq_true_eq]); "
                           "generalize hR : List.foldl max 0 _ = R; (first "
                           "| (have hf := Refine.foldl_max_pairs _ _ _ _ hR; beta_reduce at hf) "
                           "| (have hf := Refine.foldl_max_filter_pairs _ _ _ _ hR; beta_reduce at hf) "
                           "| (have hf := Refine.foldl_max_facts_eq _ _ hR; simp only [List.mem_flatMap, List.mem_map, "
                           "List.mem_range, List.mem_filter] at hf)); "
                           "clear hR; obtain ⟨hA, hB⟩ := hf; (repeat' apply And.intro) <;> (try apply Iff.intro) <;> "
                           "(try intros) <;> (try rcases hA with hA | ⟨i0, hi0, j0, hj0, hx0⟩) <;> (try split at hx0) <;> grind")
        # fitted (Verina advanced_45, gpt-5.4-mini 2026-11-23): the result is `max(L)` of the spec's own enumeration
        # `L` (a ``flatMap``), the spec "some element of `L` is the result, all are <= it", in the case the input list
        # is not empty (``MAX_OF_LIST``); `L` is not empty from its first row, or (subarrays filtered `≠ []`,
        # advanced_75) from the one-element subarray at the start of the input list `X`
        own = definition[1].split("\ndef ", 1)[0] if len(definition) > 1 else ""
        lists = [v for v, tv in binders if tv.startswith("List")]
        if (obligation.kind == "term" and ".max?.get!" in obligation.statement and "flatMap" in obligation.statement
                and ".all" in own and (".any" in own or ".contains" in own) and lists):
            x = lists[0]
            # first: it is gated narrowly and takes ~220 s, so the step budget is not spent on the others before it
            tactics.insert(0,f"unfold {post}; (try unfold {pre} at *); (try dsimp only); (try split) <;> first\n"
                           "  | (simp_all; done)\n"
                           "  | ((try rw [if_neg (by simp_all)]); "
                           "(try simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel])\n"
                           f"     {MAX_OF_LIST}\n"
                           "     first | apply hmax | apply hmaxc\n"
                           "     first\n"
                           "     | (rw [Ne, List.flatMap_eq_nil_iff]; push_neg; refine ⟨0, by simp, ?_⟩; "
                           "first | (simp_all [← List.length_pos_iff_ne_nil]; done) "
                           "| (simp_all [List.length_eq_zero_iff]; done) | (simp_all; omega))\n"
                           f"     | (apply List.ne_nil_of_mem (a := (({x}.drop 0).take 1).sum); "
                           "simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range]; "
                           f"refine ⟨({x}.drop 0).take 1, ⟨⟨0, by omega, 1, by omega, rfl⟩, ?_⟩, rfl⟩; "
                           f"rcases {x} with _ | ⟨a, t⟩ <;> simp_all))")
        # the result is `min(L)` (``L.min?.get!``) of an enumeration over indices, ``(range n).map f`` or
        # ``(range n).flatMap (fun i => (range m).map (f i))``, and the spec says "some element attains it, every
        # element is >= it" with `any`/`all` over the arrays or lists: `L` is named from the statement, its minimum is
        # a member and a lower bound (``List.min?_eq_some_iff``), and each part follows by indices (Verina basic_54,
        # gpt-5.4-mini 2026-11-30: the closest pair of two arrays)
        enum = _arg_before(obligation.statement, ".min?.get!")
        if (obligation.kind == "term" and enum and "List.range" in enum and ".all" in own and ".any" in own):
            facts = []
            for t in ("Nat", "Int"):
                facts.append(f"(have hmin : ∀ (L : List {t}), L ≠ [] → L.min?.get! ∈ L ∧ ∀ x ∈ L, L.min?.get! ≤ x := "
                             "(fun L h => by obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_ne_nil h); "
                             f"rw [hm]; exact List.min?_eq_some_iff.mp hm)\n"
                             f"     obtain ⟨hmem, hle⟩ := hmin {enum} (by first "
                             "| (rw [Ne, List.flatMap_eq_nil_iff]; push_neg; exact ⟨0, by simp; omega, "
                             "List.ne_nil_of_length_pos (by simp; omega)⟩) "
                             "| exact List.ne_nil_of_length_pos (by simp; omega) "
                             "| (simp_all [← List.length_pos_iff_ne_nil]; done)))")
            tactics.insert(0, f"unfold {post}; (try unfold {pre} at *)\n"
                           f"  first\n  | {facts[0]}\n  | {facts[1]}\n"
                           "  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem hle\n"
                           "  refine ⟨?_, ?_⟩ <;> first\n"
                           "  | (obtain ⟨i, hi, j, hj, he⟩ := hmem; simp only [Array.any_eq_true, List.any_eq_true]; "
                           "exact ⟨i, hi, j, hj, by simp_all [getElem!_pos]⟩)\n"
                           "  | (obtain ⟨i, hi, he⟩ := hmem; simp only [Array.any_eq_true, List.any_eq_true]; "
                           "exact ⟨i, hi, by simp_all [getElem!_pos]⟩)\n"
                           "  | (simp only [Array.all_eq_true, List.all_eq_true, decide_eq_true_eq]; intro i hi j hj; "
                           "simpa [getElem!_pos, hi, hj] using hle _ ⟨i, hi, j, hj, rfl⟩)\n"
                           "  | (simp only [Array.all_eq_true, List.all_eq_true, decide_eq_true_eq]; intro i hi; "
                           "simpa [getElem!_pos, hi] using hle _ ⟨i, hi, rfl⟩)")
        # the result is the element with the smallest (largest) key, ``L.foldl (fun best p => if k p < k best then p else
        # best) (L.headD d)`` (``<``/``≤``; ``>``/``≥``) over an enumeration `L` (``(range n).map``/``flatMap``, maybe
        # mapped again): proved inside the tactic for any key `k`, it is the start or a member and its key bounds every
        # member's; the start ``headD`` is a member since `L` is not empty, the member is taken apart into its indices, and
        # each part of the spec closes from these (HumanEval he_020, gpt-5.4-mini 2026-11-10: the closest pair, the ordered
        # pair with the smallest gap over all `i < j`)
        arg = re.search(r"\.foldl \(fun (\w+) (\w+) => if (.+?) (<|≤|>|≥) (.+?) then \2 else \1\) \(\(?[\w.]+\)?\.headD ",
                        obligation.statement)
        rtype = _result_type(self.task.prelude, post)
        if (obligation.kind == "term" and arg and rtype and "List.range" in obligation.statement
                and re.sub(rf"\b{arg.group(2)}\b", arg.group(1), arg.group(3)) == arg.group(5)):
            best, p, key, op = arg.group(1), arg.group(2), arg.group(3), arg.group(4)
            tactics.insert(0, _argbest_tactic(post, pre, rtype, best, p, key, op))
        # the spec orders adjacent entries, ``∀ k, k < result.length - 1 → R result[k]! result[k + 1]!``, and the result is
        # built from ``List.range`` (``filter``, ``map``, ``reverse``, rows by ``flatMap``): `R` holds pairwise by
        # construction (``pairwise_lt_range``, ``pairwise_flatMap``), which gives the adjacent entries
        # (``pairwise_iff_getElem``) and no duplicates when `R` is strict; membership parts by the list's own facts
        # (HumanEval he_087, gpt-5.4-mini 2026-11-10: the coordinates of `x`, rows up and columns down)
        adjacent = _adjacent_relation(own)
        result_term = _arg_before(obligation.statement, " h_precond")
        if (obligation.kind == "term" and adjacent and rtype.startswith("List ") and "List.range" in result_term
                and (".flatMap" in result_term or ".filter" in result_term)):
            tactics.insert(0, _ordered_tactic(post, pre, rtype[5:].strip(), adjacent, result_term))
        # a sorted array (the precondition's ``List.Pairwise (· ≤ ·) a.toList``) and facts about its prefix/suffix,
        # ``(a.take n).all p`` / ``(a.drop n).all p``: both in index form (``arr_all_take_iff``/``arr_all_drop_iff``),
        # the order as "i ≤ k → a[i]! ≤ a[k]!" (``sorted_arr_le``), and each index fact by ``grind`` (Verina basic_51,
        # gpt-5.4-mini 2026-11-30: a binary search moving `low` past `mid` when `a[mid] < key`)
        pre_own = self.task.prelude.split(f"def {pre}", 1)
        pre_own = pre_own[1].split("\ndef ", 1)[0] if len(pre_own) > 1 else ""
        sorted_arrays = re.findall(r"List\.Pairwise \(· ≤ ·\) (\w+)\.toList", pre_own)
        if (sorted_arrays and ".all" in obligation.statement
                and (".take" in obligation.statement or ".drop" in obligation.statement)):
            facts = "".join(f"have hsrt{n} := Refine.sorted_arr_le {arr} (by first | exact h_precond | exact h_precond.1 "
                            "| exact h_precond.2.1 | exact h_precond.2.2.1 | exact h_precond.2.2.2 | simp_all)\n  "
                            for n, arr in enumerate(sorted_arrays))
            tactics.insert(0, f"(try beta_reduce); (try simp only [{pre}] at h_precond)\n  {facts}"
                           "simp only [Refine.arr_all_take_iff, Refine.arr_all_drop_iff, decide_eq_true_eq, ge_iff_le] at *\n"
                           "  (repeat' apply And.intro) <;> (try intro k hk1 hk2) <;> first | omega | grind | (simp_all; done)")
        # a loop that builds its result one element at a time, ``(i + 1, acc ++ [v])``, under the invariant
        # ``acc.length = i ∧ ∀ j < i, P j acc[j]!``: the old entries keep their facts (``getElem_bang_append``), and the new
        # one's facts about the prefix ``xs.take (i + 1)`` follow from the previous entry's and ``take_succ_bang`` (by
        # ``grind``) (HumanEval he_009, gpt-5.4-mini and gpt-oss-120b 2026-12-02: the running maximum)
        app = re.search(r"\(\(\((\w+) \+ 1, (\w+) \+\+ \[", obligation.statement)
        # (also with one more arithmetic conjunct after the two, ``(len = i ∧ ∀ ...) ∧ i ≤ len(xs)``: gpt-oss-120b,
        # he_009 2026-12-03)
        inv = re.search(r"\((?P<h>h\d+i) : \((?P<extra>\()?\((?P<acc>\w+)\.length = (?P<i>\w+)\) ∧ "
                        r"\(∀ (?P<j>\w+)(?: < (?P=i),|, \((?P=j) < (?P=i)\) →)", obligation.binders)
        guard = re.search(r"\((h\d+g) : \(\w+ < (\w+)\.length\)\)", obligation.binders)
        xs = re.search(r"\((\w+)\.take \(\w+ \+ 1\)\)", obligation.binders)
        if (app and inv and guard and xs and app.group(1) == inv.group("i") and app.group(2) == inv.group("acc")
                and guard.group(2) == xs.group(1)):
            hi, acc, hg, arr = inv.group("h"), inv.group("acc"), guard.group(1), xs.group(1)
            close = "first | (simp only [List.getElem!_cons_zero]; grind) | grind | (simp_all [List.mem_append]; done)"
            take_apart, put_back = (("⟨⟨hlen_, hj_⟩, hr_⟩", "⟨⟨⟨by simp [hlen_], fun jj hjj => ?_⟩, by omega⟩, by omega⟩")
                                    if inv.group("extra") else
                                    ("⟨hlen_, hj_⟩", "⟨⟨by simp [hlen_], fun jj hjj => ?_⟩, by omega⟩"))
            tactics.insert(0, f"dsimp only\n  obtain {take_apart} := {hi}\n"
                           f"  refine {put_back}\n"
                           "  rw [Refine.getElem_bang_append]\n"
                           f"  by_cases hlt_ : jj < {acc}.length\n"
                           "  · rw [if_pos hlt_]; exact hj_ jj (by omega)\n"
                           "  · rw [if_neg hlt_]\n"
                           f"    obtain rfl : jj = {inv.group('i')} := by simp at hjj; omega\n"
                           "    simp only [hlen_, Nat.sub_self]\n"
                           "    first\n"
                           "    | (obtain ⟨kk, rfl⟩ : ∃ kk, jj = kk + 1 := ⟨jj - 1, by omega⟩\n"
                           "       have hprev_ := hj_ kk (by omega)\n"
                           f"       rw [Refine.take_succ_bang {arr} (kk + 1) {hg}]\n"
                           "       simp only [Nat.add_sub_cancel] at *\n"
                           f"       {close})\n"
                           f"    | (rw [Refine.take_succ_bang {arr} jj {hg}]; {close})")
        # the second-smallest distinct value written ``sorted(dedup(l))[1]``: the sorted, deduplicated list is strictly
        # increasing (``pairwise_mergeSort_le_int``, ``nodup_dedup``), so with two different members its second entry
        # is a member, above the first, and below every member that has a smaller one (HumanEval he_090, gpt-5.4-mini and
        # gpt-oss-120b 2026-12-02)
        second = re.search(r"(\w+)\.dedup\.mergeSort\[1\]!", obligation.statement)
        if second and "∃" in own and "→" in own:
            lst = second.group(1)
            tactics.insert(0, f"unfold {post}; (try unfold {pre} at *); dsimp only\n"
                           f"  obtain ⟨x_, hx_, y_, hy_, hxy_⟩ : ∃ x ∈ {lst}, ∃ y ∈ {lst}, x ≠ y := by\n"
                           "    by_contra hc_; push_neg at hc_; first | grind | (simp_all; done) | exact absurd hc_ ‹_›\n"
                           f"  generalize hs_ : {lst}.dedup.mergeSort (fun a b => decide (a ≤ b)) = s\n"
                           f"  have hmem_ : ∀ x, x ∈ s ↔ x ∈ {lst} := fun x => by rw [← hs_]; exact Refine.mem_dedup_mergeSort {lst} x\n"
                           f"  have hsort_ : s.Pairwise (fun a b => a ≤ b) := by rw [← hs_]; exact Refine.pairwise_mergeSort_le_int {lst}.dedup\n"
                           f"  have hnd_ : s.Nodup := by rw [← hs_]; exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup {lst})\n"
                           "  have hlt_ : s.Pairwise (fun a b => a < b) := (hsort_.and hnd_).imp (fun h => lt_of_le_of_ne h.1 h.2)\n"
                           "  have hx' := (hmem_ x_).mpr hx_\n"
                           "  have hy' := (hmem_ y_).mpr hy_\n"
                           "  clear hs_ hsort_ hnd_\n"
                           "  rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩\n"
                           "  · simp at hx'\n"
                           "  · simp at hx' hy'; exact absurd (hx'.trans hy'.symm) hxy_\n"
                           "  · simp only [List.pairwise_cons, List.mem_cons] at hlt_\n"
                           "    obtain ⟨ha, hb, -⟩ := hlt_\n"
                           "    have hab : a < b := ha b (Or.inl rfl)\n"
                           "    have h1b : (a :: b :: t)[1]! = b := rfl\n"
                           "    rw [h1b]\n"
                           "    refine ⟨(hmem_ b).mp (by simp), ⟨a, (hmem_ a).mp (by simp), hab⟩, ?_⟩\n"
                           "    intro z hz hex\n"
                           "    obtain ⟨m, hm, hmz⟩ := hex\n"
                           "    have hz' := (hmem_ z).mpr hz\n"
                           "    have hm' := (hmem_ m).mpr hm\n"
                           "    simp only [List.mem_cons] at hz' hm'\n"
                           "    rcases hz' with hza | hzb | hzt\n"
                           "    · rw [hza] at hmz\n"
                           "      rcases hm' with hma | hmb | hmt\n"
                           "      · rw [hma] at hmz; exact absurd hmz (lt_irrefl _)\n"
                           "      · rw [hmb] at hmz; exact absurd (lt_trans hab hmz) (lt_irrefl _)\n"
                           "      · exact absurd (lt_trans (ha m (Or.inr hmt)) hmz) (lt_irrefl _)\n"
                           "    · exact le_of_eq hzb.symm\n"
                           "    · exact le_of_lt (hb z hzt)")
        # a bounded search for a power, ``(range (n.toNat + 1)).any (fun x => b ^ x = n ...)``, after the task's own power
        # function is rewritten to ``^`` (``_library_equations``): a witness is below ``n`` since ``x < b ^ x``
        # (Verina advanced_23: a power of two)
        libeq = [h.name for h in self.helpers if h.name.startswith("auto_libeq_")]
        if libeq and ".any" in stmt and "List.range" in stmt:
            bound = " | ".join(f"(have := Refine.int_lt_pow {b} x (by norm_num); omega)" for b in (2, 3, 4, 10))
            tactics.append(f"unfold {post}; (try unfold {pre} at *); {NORMALIZE}(try simp only [{', '.join(libeq)}] at *); split <;> "
                           "rename_i h <;> simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h ⊢ <;> first "
                           "| (obtain ⟨x, _, hx⟩ := h; exact ⟨x, hx⟩) "
                           f"| (rintro ⟨x, hx, hn⟩; apply h; refine ⟨x, ?_, hx, hn⟩; first | {bound}) "
                           # the condition split between the search and a case's hypothesis (``n > 0`` known from a
                           # ``cases`` step, the search testing only ``pow 2 x = n``: gpt-5.4-mini, advanced_23)
                           "| (obtain ⟨x, _, hx⟩ := h; exact ⟨x, by first | exact hx | (exact ⟨hx, by omega⟩) | simp_all⟩) "
                           f"| (rintro ⟨x, hx⟩; apply h; (try obtain ⟨hx, _⟩ := hx); exact ⟨x, by first | {bound}, "
                           "by first | exact hx | simp_all⟩)")
        # quantifiers over ``zipIdx`` pairs in the postcondition read as quantifiers over indices, then grind with the loop's
        # facts (Verina advanced_42: an invariant on all pairs a < b < i at the loop's exit)
        post_def = definition[1].split("\ndef ", 1)[0] if len(definition) > 1 else ""
        if "zipIdx" in stmt + post_def:
            # (the loop variable equal to the length at the exit, ``i ≤ l.length`` and ``¬ i < l.length``, substituted: grind
            # times out instantiating the invariant's quantifiers at both)
            binders = _binder_types(obligation.binders)
            # (only a variable the statement compares with the length: a failing ``by omega`` is logged, not caught by try)
            ends = [(v, l) for v, tv in binders if tv in ("Nat", "ℕ") for l, tl in binders if tl.startswith("List")
                    if re.search(rf"¬ ?\({v} < {l}\.length\)", obligation.binders + obligation.statement)]
            at_end = "".join(f"(try (obtain rfl : {v} = {l}.length := by omega)); " for v, l in ends)
            gone = {v for v, _ in ends}
            # ... and a value the invariant describes by "v > 0 → a witness" split at 0, the witness taken (the result is 0
            # exactly when no pair gains: grind alone instantiates the bound at the wrong indices)
            zero = [f"(rcases Nat.eq_zero_or_pos {v} with h_z | h_z) <;> (try subst h_z) <;> "
                    f"(try (have h_e := ‹{v} > 0 → _› h_z; casesm* Exists _, _ ∧ _)) <;> "
                    for v, tv in binders if tv in ("Nat", "ℕ") and v not in gone
                    and re.search(rf"\(?{v} > 0\)? →", obligation.binders)][:1]
            # (tried first, the split one leading: behind the generic tactics the step's budget ran out before them,
            # gpt-5.4-mini advanced_42 2026-11-23, 7 tactics in 637 s; the split one closes it in 43 s)
            tactics[0:0] = [f"unfold {post}; (try unfold {pre} at *); simp only [Refine.pairwise_zipIdx_iff, "
                            "Refine.zipIdx_all_iff, Refine.zipIdx_any_iff, decide_eq_true_eq, Bool.or_eq_true, "
                            f"Bool.and_eq_true, ge_iff_le]; (try casesm* _ ∧ _); {at_end}{split}(repeat' apply And.intro) <;> "
                            "(try apply Iff.intro) <;> (try intros) <;> grind" for split in zero + [""]]
        # a value missing from a strictly increasing list of naturals: the first index i with ``l[i] ≠ i`` is not in the list
        # (``sorted_nat_not_mem``; Verina advanced_73: the smallest missing number)
        pre_def = self.task.prelude.split(f"def {pre}", 1)
        if "∉" in stmt + post_def and len(pre_def) > 1 \
                and "Pairwise (· < ·)" in pre_def[1].split("\ndef ", 1)[0]:
            tactics.append(start + "(try casesm* _ ∧ _); (repeat' apply And.intro) <;> first | assumption "
                                   "| (apply Refine.sorted_nat_not_mem <;> first | assumption | omega | (simp_all; done) | grind) "
                                   "| (apply Refine.idx_prefix_mem <;> first | assumption | omega) "
                                   "| (intros; simp_all; done)")
        # ... and a list sorted by ``≤``, membership possibly written ``List.elem`` (``sorted_le_not_mem``; Verina basic_33)
        if ("∉" in stmt + post_def or "List.elem" in post_def) and len(pre_def) > 1 \
                and "Pairwise (· ≤ ·)" in pre_def[1].split("\ndef ", 1)[0]:
            tactics.append(start + "(try casesm* _ ∧ _); (try simp only [List.elem_eq_mem, decide_eq_true_eq] at *); "
                                   "(repeat' apply And.intro) <;> first | assumption "
                                   "| (apply Refine.sorted_le_not_mem <;> first | assumption | omega | (simp_all; done) | grind) "
                                   "| (intros; simp_all; done)")
        # a loop step that extends a prefix fact ``∀ j < i, Q j`` to ``i + 1``: ``j < i`` from the invariant, ``j = i`` from the
        # guard, before any simp rewrites the two copies of ``Q`` apart (Verina advanced_52: ``i + 1`` after a search loop)
        if re.search(r"∀ \w+ < \w+,", obligation.statement) and "+ 1)" in obligation.statement:
            tactics.append("(try beta_reduce); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try omega) <;> "
                           "(try (intro j_x hj_x; rcases Nat.lt_succ_iff_lt_or_eq.mp hj_x with hj_x | rfl)) <;> "
                           "first | assumption | omega | solve_by_elim | (simp_all; done)")
        # induction along a recursive function of the task (he_038: ``encodeGroups`` applied three times is the identity)
        for f in self._recursive_defs():
            for var, typ in _binder_types(obligation.binders):
                if typ.startswith("List"):
                    tactics.append(start + f"induction {var} using {f}.induct <;> first | (simp_all [{f}]; done) | grind [{f}]")
                elif typ == "String":
                    tactics.append(start + f"generalize {var}.toList = l at *; induction l using {f}.induct <;> "
                                           f"first | (simp_all [{f}]; done) | grind [{f}]")
        return tactics

    def _max_tactic(self, obligation: Obligation, plain: List[str], normalize: str = NORMALIZE) -> str:
        post, pre = self.task.post_name, self.task.pre_name
        simp = f"simp [{', '.join(plain)}]" if plain else "simp"
        lists = [v for v, typ in _binder_types(obligation.binders) if typ.startswith("List")]
        cases = "".join(f" | (cases {v} <;> simp_all <;> wit_search)" for v in lists)
        # each alternative ends in ``done``: one that leaves goals would otherwise win the ``first``
        nonempty = ("first | (apply List.ne_nil_of_length_pos; simp; done) | (simp; done) "
                    "| (intro hnil; have := congrArg List.length hnil; simp at this; done) "
                    f"| ({simp} <;> first | (refine ⟨[], ?_⟩; simp [Refine.allsub_nil_mem_arr, Refine.allsub_nil_mem]; done) "
                    f"| wit_search{cases})")
        member = f"first | (simp; done) | ({simp} <;> wit_search)"
        apply = (f"first | (refine Refine.maxlist_int _ ?_; {nonempty}) | (refine Refine.maxlist_nat _ ?_; {nonempty}) "
                 f"| (refine Refine.maxlist_int_any _ ?_; {nonempty}) | (refine Refine.maxlen_spec _ ?_; {member})")
        return (f"unfold {post}; (try unfold {pre} at *); {normalize}(try dsimp only at *); (try intros); (try split) <;> "
                f"(try (exfalso; simp_all; done)) <;> first | ({apply}) | ((repeat' apply And.intro) <;> (try intros) <;> "
                f"first | (exfalso; contradiction) | ({apply}) | (left; exact ⟨‹_›, rfl⟩) | (right; refine ⟨‹_›, ?_⟩; {apply}))")

    def _library_equations(self) -> bool:
        """Recognise the task's own recursive functions as library functions, by their signature, and admit the equation as
        a helper lemma when Lean proves it: ``f (b : T) (e : Nat) : T`` as ``b ^ e`` (Verina advanced_23), ``f : List Nat →
        Nat`` as ``Nat.ofDigits`` in base 10 or 2 (advanced_5), ``f (x : T) (l : List T) : List T`` with a ``let rec aux``
        as ``l.filter (· = x)`` (advanced_1). True when an equation was added."""
        prelude = self.task.prelude
        recursive = set(self._recursive_defs())
        found = False
        heads = list(re.finditer(r"(?m)^def\s+([A-Za-z_][\w']*)\s*((?:\([^()]*\)\s*)*):\s*([^\n]+?)\s*(?::=|$)", prelude))
        for m in heads:
            name, binders, ret = m.group(1), m.group(2), m.group(3).strip()
            body = re.split(r"(?m)^\S", prelude[m.end():], maxsplit=1)[0]
            params = [(n, typ.strip()) for names, typ in re.findall(r"\(([^():]+):\s*([^()]+)\)", binders)
                      for n in names.split()]
            types = [typ for _, typ in params]
            f = f"_root_.{name}"
            cands = []
            if len(params) == 2 and types == [ret, "Nat"] and ret in ("Int", "Nat") and name in recursive:
                b, e = params[0][0], params[1][0]
                cands.append((f"∀ ({b} : {ret}) ({e} : Nat), {f} {b} {e} = {b} ^ {e}",
                              f"by\n  intro {b} {e}; induction {e} with\n  | zero => simp [{f}]\n"
                              f"  | succ n ih => simp only [{f}, ih, pow_succ]; ring"))
            if not params and ret.replace(" ", "") == "ListNat→Nat":
                for base in (10, 2):
                    cands.append((f"∀ (l : List Nat), {f} l = Nat.ofDigits {base} l",
                                  f"by\n  intro l; induction l with\n  | nil => simp [{f}, Nat.ofDigits]\n"
                                  f"  | cons d ds ih => simp [{f}, Nat.ofDigits, ih]"))
            if len(params) == 2 and types[1] == f"List {types[0]}" and ret == types[1] and "let rec aux" in body:
                x, l = params[0][0], params[1][0]
                cands.append((f"∀ ({x} : {types[0]}) ({l} : {types[1]}), {f} {x} {l} = {l}.filter (fun y => decide (y = {x}))",
                              f"by\n  intro {x} {l}; unfold {f}; induction {l} with\n  | nil => simp [{f}.aux]\n"
                              f"  | cons y ys ih => simp only [{f}.aux, List.filter_cons]; split <;> simp_all"))
            # ``f (v : T) : List T → Nat`` counting ``v`` (Verina advanced_56: ``countVal``)
            if len(params) == 1 and ret.replace(" ", "") == f"List{types[0]}→Nat".replace(" ", "") and name in recursive:
                v = params[0][0]
                cands.append((f"∀ ({v} : {types[0]}) (l : List {types[0]}), {f} {v} l = l.count {v}",
                              f"by\n  intro {v} l; induction l with\n  | nil => simp [{f}]\n"
                              f"  | cons y ys ih => simp only [{f}, ih, List.count_cons]; split <;> simp_all"))
            # ``f (xs ys : List T) : Bool`` deciding "xs is a subsequence of ys" (Verina advanced_56: ``isSubsequence``)
            if len(params) == 2 and types[0] == types[1] and types[0].startswith("List") and ret == "Bool" \
                    and name in recursive:
                xs, ys = params[0][0], params[1][0]
                cands.append((f"∀ ({xs} {ys} : {types[0]}), {f} {xs} {ys} = true ↔ {xs}.Sublist {ys}",
                              f"by\n  intro {xs} {ys}; induction {xs}, {ys} using {f}.induct <;> simp_all [{f}]\n"
                              "  all_goals grind [List.cons_sublist_cons, List.sublist_cons_iff]"))
            for k, (statement, proof) in enumerate(cands):
                if self._admit(HelperLemma(f"auto_libeq_{name}_{k}", statement, proof)) is None:
                    found = True
                    break
        return found

    def _recursive_defs(self) -> List[str]:
        """The task's own functions defined by recursion on their argument (they have an ``.induct`` principle)."""
        out = []
        for name in self._task_defs():
            body = re.split(rf"(?m)^\s*(?:@\[[^\]]*\]\s*)?def\s+{re.escape(name)}\b", self.task.prelude, maxsplit=1)
            if len(body) > 1 and re.search(rf"\b{re.escape(name)}\b", re.split(r"(?m)^\S", body[1], maxsplit=1)[0]):
                out.append(name)
        return out

    def _cases_tactic(self, obligation: Obligation) -> Optional[str]:
        """A postcondition over inputs of a sum type (HumanEval's ``PyVal``, ``Option``, ``Bool``, or an ``inductive`` of the
        task): case-split those inputs, then simplify (he_092: ``cases x <;> cases y <;> cases z <;> simp``)."""
        if obligation.body is not None or self.task.post_name not in obligation.statement:
            return None
        inductives = set(re.findall(r"(?m)^\s*inductive\s+([A-Za-z_][A-Za-z0-9_']*)", self.task.prelude)) | {"PyVal", "Bool"}
        names = []
        depth, start = 0, None
        for k, ch in enumerate(obligation.binders):
            if ch == "(":
                if depth == 0:
                    start = k + 1
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and start is not None and ":" in obligation.binders[start:k]:
                    vs, typ = obligation.binders[start:k].split(":", 1)
                    head = typ.strip().split()[0] if typ.strip() else ""
                    if head in inductives or head == "Option":
                        names += [v for v in vs.split() if not v.startswith("h")]
        if not names or len(names) > 3:
            return None
        post = self.task.post_name
        split = " <;> ".join(f"cases {v}" for v in names)
        return (f"((try unfold {post} at *); {split} <;> (first | (simp_all; done) | (simp_all <;> omega) | (simp_all <;> grind) "
                f"| (decide) | grind))")

    def _prove_as_helper(self, obligation: Obligation, name: str, tactic: str) -> bool:
        """Prove the obligation with ``tactic`` in a command of its own; on success keep the proof as an automatic helper
        lemma, so that the final certificate (which re-runs only the common cascade, ``refine_auto``) closes this proof site
        by ``apply`` too."""
        names = _binder_names(obligation.binders)
        if names is None:
            return False
        portfolio = "refine_portfolio" in tactic
        source = obligation.source(f"{name}_alt", tactic)
        if portfolio:
            source = source.replace("set_option maxHeartbeats 200000 in", "set_option maxHeartbeats 0 in", 1)
        ckey = cache.key("helper", self._context_hash(), self._normalise(source, f"{name}_alt"))
        hit = cache.get(ckey)
        if hit is not None:
            self.counts["cache_hit"] += 1
            if not hit.get("ok"):
                return False
            return self._admit(HelperLemma(f"auto_{len(self.helpers)}_{name}"[:60], hit["statement"], hit["proof"])) is None
        reply = self._run(source, timeout=PORTFOLIO_TIMEOUT if portfolio else None)
        if reply.timed_out:
            return False
        if reply.errors or reply.goals:
            cache.put(ckey, {"ok": False})
            return False
        if portfolio:
            # replay only the alternatives that closed a goal (the lemma is re-proved on every reload and in the certificate)
            closers = list(dict.fromkeys(m.group(1).strip() for info in reply.infos
                                         for m in [PORTFOLIO_CLOSER.match(info.strip())] if m))
            replay = "refine_portfolio [" + ", ".join(json.dumps(c, ensure_ascii=False) for c in closers) + "]"
            tactic = tactic.replace("refine_portfolio", replay)
        statement = f"∀ {obligation.binders}, {obligation.statement}" if obligation.binders.strip() else obligation.statement
        intro = f"  intro {' '.join(names)}\n" if names else ""
        lemma = HelperLemma(f"auto_{len(self.helpers)}_{name}"[:60], statement,
                            f"by\n{intro}  {with_bound(tactic, obligation.bound)}")
        accepted = self._admit(lemma) is None
        if accepted:
            cache.put(ckey, {"ok": True, "statement": lemma.statement, "proof": lemma.proof})
        return accepted

    def _portfolio_prove(self, obligation: Obligation, name: str) -> bool:
        """The combined cascade died on a Lean resource limit: run its groups one by one (each its own command and budget).
        A group that proves the obligation becomes an automatic helper lemma, so that the final certificate closes this
        proof site by ``apply`` instead of re-running the cascade that exploded."""
        make_cascade([h.name for h in self.helpers], self._task_defs(), self.task.pre_name)
        groups = PORTFOLIO_CACHE.get((tuple(h.name for h in self.helpers), ", ".join(self._task_defs()), self.task.pre_name), [])
        return any(not self._out_of_time() and self._prove_as_helper(obligation, f"{name}_g{k}", group)
                   for k, group in enumerate(groups))

    def _check(self, obligation: Obligation, name: str) -> Verdict:
        verdict = self._check_once(obligation, name)
        # proved, ill-formed, or false: no prover can do more. A timeout of the common cascade is not a verdict on the
        # tactics below, each run on its own: they are tried as for an unproved obligation (Verina advanced_29,
        # 2026-11-25: its shape tactic proves the step in 8 s, but with a cold cache the cascade timed out first and
        # the shape tactics were never tried; with a warm cache the cascade's stored "unproved" let them run)
        if verdict.status not in ("UNPROVED", "TIMEOUT") or verdict.counterexample:
            return verdict
        # the task's hand-written recursive helpers recognised as library functions (``pow`` is ``^``, a digit fold is
        # ``Nat.ofDigits``, a ``let rec`` filter is ``List.filter``): proved once, they join the cascade's rewrite rules
        if not self._libeq_tried:
            self._libeq_tried = True
            with self.phase("library_equations"):
                added = self._library_equations()
            if added:
                verdict = self._check_once(obligation, name)
                if verdict.status not in ("UNPROVED", "TIMEOUT") or verdict.counterexample:
                    return verdict
        # tactics the common cascade does not contain (they depend on this obligation): each proof found becomes a helper
        specials = []
        if getattr(self, "fitted_task", None):         # task-specific tactics (``fitted.py``, only with ``--fitted``):
            from FormalLLM.lean import fitted          # first, so the step budget is not spent before them
            specials += fitted.tactics_for(self.fitted_task, obligation.statement)
        specials += [t for t in (self._witness_tactic(obligation), self._cases_tactic(obligation)) if t]
        specials += self._shape_tactics(obligation)
        with self.phase("specials"):
            if any(not self._out_of_time() and self._prove_as_helper(obligation, f"{name}_s{k}", t)
                   for k, t in enumerate(specials)):
                return Verdict(obligation, "PROVED", seconds=verdict.seconds)
        with self.phase("portfolio_groups"):
            if (not self._out_of_time() and ("resource limit" in verdict.message or "proof failed" in verdict.message)
                    and self._portfolio_prove(obligation, name)):
                return Verdict(obligation, "PROVED", seconds=verdict.seconds)
        with self.phase("hammer"):
            if HAMMER and any(not self._out_of_time() and self.timing["hammer"] < HAMMER_BUDGET
                              and self._prove_as_helper(obligation, f"{name}_h{k}", t)
                              for k, t in enumerate(self._hammer_tactics(obligation))):
                return Verdict(obligation, "PROVED", seconds=verdict.seconds)
        return verdict

    def _hammer_tactics(self, obligation: Obligation) -> List[str]:
        """Lean's own hammer, the counterpart of the paper's CoqHammer: premise selection over all of Mathlib (Sine Qua Non,
        the selector of Isabelle's Sledgehammer, built into Lean 4.34) feeding ``grind`` / ``solve_by_elim``, plus ``exact?``
        and ``try?`` (Lean's portfolio of strategies). Like CoqHammer's provers, each covers goals the others miss, so they
        run as a portfolio of separate commands, each under its own heartbeat limit; a proof found becomes a helper lemma."""
        if obligation.body is not None:
            return []
        prep = (f"(try unfold {self.task.post_name} {self.task.pre_name} at *); (try dsimp only at *); (try intros); "
                f"(try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> ")
        if ATP:
            # each goal on its own, by the first of: the cascade, the generic closers, the library search, try?, the external
            # hammer (``refine_portfolio`` in ``LeanEnv/Hammer.lean``); each under its own heartbeat budget
            # (no second attempt without ``prep``: ``auto_close`` splits the goal itself, and a failing portfolio costs
            # minutes; he_020's inner-loop invariant spent 435 s + 508 s on the two attempts)
            return [prep + "refine_portfolio"]
        return [prep + "first | (solve_by_elim +suggestions) | exact? | (grind +suggestions) | (simp_all; grind +suggestions)",
                prep + "try?",
                "try?"]

    def _check_once(self, obligation: Obligation, name: str) -> Verdict:
        source = obligation.source(name, self.diagnose)
        if source in self._memo:
            return self._memo[source]
        ckey = cache.key("check", self._context_hash(), self._normalise(source, name))
        hit = cache.get(ckey)
        if hit is not None:
            self.counts["cache_hit"] += 1
            verdict = Verdict(obligation, hit["status"], hit.get("message", ""), hit.get("unsolved", []),
                              hit.get("counterexample"))
            self._add_value(verdict, obligation)
            self._memo[source] = verdict
            return verdict
        reply = self._run(source)
        if reply.timed_out:
            verdict = Verdict(obligation, "TIMEOUT", "Lean gave no answer within the time limit", seconds=reply.seconds)
        elif reply.errors and obligation.body is None and RESOURCE_LIMIT.search(reply.errors[0]) and self._elaborates(obligation):
            # a tactic of the cascade ran into a Lean limit (recursion depth, heartbeats): ``first`` cannot catch that, so it
            # surfaced as an error. The statement itself is well-formed, so this is "the automation did not prove it", not
            # "the step is ill-formed": the step stays repairable by a proof
            verdict = Verdict(obligation, "UNPROVED", "the automation hit a Lean resource limit (" +
                              reply.errors[0].splitlines()[0][:120] + "); the statement itself is well-formed",
                              seconds=reply.seconds)
        elif reply.errors and obligation.body is None and self._elaborates(obligation):
            # any other error of the cascade on a statement that type-checks is a failed proof, not an ill-formed step (an
            # alternative that succeeded without closing its goal ended in "unsolved goals": he_012)
            verdict = Verdict(obligation, "UNPROVED", "the automation's proof failed (" +
                              reply.errors[0].splitlines()[0][:120] + "); the statement itself is well-formed",
                              seconds=reply.seconds)
        elif reply.errors:
            verdict = Verdict(obligation, "ILL_FORMED", reply.errors[0][:600], seconds=reply.seconds)
        elif reply.goals:
            verdict = Verdict(obligation, "UNPROVED", "no tactic of the cascade closes this", unsolved=reply.goals,
                              seconds=reply.seconds)
            if self.counterexamples:
                verdict.counterexample = self._counterexample(obligation, name)
        else:
            verdict = Verdict(obligation, "PROVED", seconds=reply.seconds)
        if verdict.status == "UNPROVED" and self.counterexamples and not verdict.counterexample:
            verdict.counterexample = self._small_scope(obligation)
        self._add_value(verdict, obligation)
        self._memo[source] = verdict
        if verdict.status != "TIMEOUT" and self.counterexamples:
            # (without the counter-example search a verdict lacks its counter-example: not stored, so that a later run
            # with the search still gets one)
            cache.put(ckey, {"status": verdict.status, "message": verdict.message, "unsolved": verdict.unsolved,
                             "counterexample": verdict.counterexample})
        return verdict

    def _elaborates(self, obligation: Obligation) -> bool:
        """The obligation's statement type-checks (its proof aside)."""
        with self.phase("elaborates"):
            reply = self._run(f"example {obligation.binders} :\n    {obligation.statement} := by\n  sorry\n")
        return not reply.timed_out and not reply.errors

    def _counterexample(self, obligation: Obligation, name: str) -> Optional[str]:
        source = (TESTING + f"theorem {name}_cex {obligation.binders} :\n    {obligation.statement} := by\n"
                  f"  (try dsimp only at *); plausible {PLAUSIBLE_CONFIG}\n")
        with self.phase("plausible"):
            reply = self._run(source, timeout=PLAUSIBLE_TIMEOUT)
        return reply.counterexample

    def _add_value(self, verdict: Verdict, obligation: Obligation) -> None:
        """A term step's value at its counter-example, added to the counter-example (gpt-4.1, HumanEval he_083,
        2026-12-26: 14 formulas refused with only `n := 2`). Also on a cache hit: the cached text lacks it."""
        if verdict.counterexample and obligation.value and "the step's value" not in verdict.counterexample:
            shown = self._value_at(obligation, verdict.counterexample)
            if shown:
                verdict.counterexample += f"\n(there the step's value is {shown})"

    def _value_at(self, obligation: Obligation, found: str) -> Optional[str]:
        """The term's value at the counter-example ``found`` (``a := 1, b := [0]``, from plausible or the small-scope
        search), as Lean prints it; ``None`` when it cannot be computed (no ``Repr``, a hypothesis needed, ...)."""
        text = found.removeprefix("the statement is false for ").strip()
        pairs = [p.split(" := ", 1) for p in re.split(r",\s+(?=[\w']+ := )", text)]
        types = {n: t for names, t in (smallscope._binders(obligation.binders) or []) for n in names}
        if not pairs or any(len(p) != 2 or p[0] not in types for p in pairs):
            return None
        lets = "".join(f"  let {n} : {types[n]} := {v}\n" for n, v in pairs)
        source = (f"set_option maxRecDepth 10000 in\n#eval show IO Unit from do\n{lets}"
                  f"  IO.println (\"VALUE_AT: \" ++ toString (repr ({obligation.value})))\n")
        with self.phase("smallscope"):
            reply = self._run(source, timeout=30.0)
        if reply.timed_out or reply.errors:
            return None
        m = re.search(r"VALUE_AT: (.*)", "\n".join(reply.infos))
        return m.group(1).strip()[:200] if m else None

    def _small_scope(self, obligation: Obligation) -> Optional[str]:
        """Every combination of small values (``smallscope.py``): the falsifying one, as the counter-example text."""
        source = smallscope.falsifier(obligation.binders, obligation.statement)
        if source is None:
            return None
        with self.phase("smallscope"):
            reply = self._run(source, timeout=60.0)
        if reply.timed_out or reply.errors:
            return None
        found = smallscope.parse("\n".join(reply.infos))
        if not found:
            # nothing among the small values: once more with naturals up to ``smallscope.WIDE_NAT`` (he_025)
            wide = smallscope.falsifier(obligation.binders, obligation.statement, wide=True)
            if wide is not None:
                with self.phase("smallscope"):
                    reply = self._run(wide, timeout=60.0)
                if not reply.timed_out and not reply.errors:
                    found = smallscope.parse("\n".join(reply.infos))
        return f"the statement is false for {found}" if found else None

    def _admit(self, lemma: HelperLemma) -> Optional[Verdict]:
        """Have Lean prove a helper lemma; ``None`` when it is accepted (and now part of the environment)."""
        if any(h.name == lemma.name for h in self.helpers):
            return Verdict(Obligation("lemma", f"helper lemma {lemma.name}", "", lemma.statement), "ILL_FORMED",
                           f"a helper lemma named {lemma.name} already exists")
        obligation = Obligation("lemma", f"helper lemma {lemma.name}", "", lemma.statement)
        with self.phase("admit_" + self._phase):
            reply = self._run(lemma.source(), timeout=PORTFOLIO_TIMEOUT if "refine_portfolio" in lemma.proof else None)
        if reply.timed_out:
            return Verdict(obligation, "TIMEOUT", "Lean gave no answer within the time limit", seconds=reply.seconds)
        if reply.errors or reply.goals:
            message = reply.errors[0][:600] if reply.errors else "the proof uses sorry"
            return Verdict(obligation, "UNPROVED", message, seconds=reply.seconds)
        self.helpers.append(lemma)
        self._env_id = None                       # the next command reloads the environment with the lemma in it
        return None

    def _parent_of(self, goal_id: int) -> Optional[Node]:
        for node in self.nodes.values():
            if any(child.goal.id == goal_id for child in node.children):
                return node
        return None

    def _run_the_loop(self, node: Node, law: Law, bad: List[Verdict]) -> None:
        """For a step of a loop that was refused, replace a missing or weak counter-example by a run of the loop (``dynamic.py``)."""
        from FormalLLM.lean import dynamic
        from FormalLLM.lean.laws import Cases, Loop, Term
        finding = None
        try:
            with self.phase("dynamic"):
                if isinstance(law, Term):
                    # the step may be one branch of `cases` steps under the loop's body: run it while the state is in
                    # that branch (gpt-oss-120b, Verina advanced_12)
                    child, parent = node, self._parent_of(node.goal.id)
                    while parent is not None and isinstance(parent.law, Cases):
                        child, parent = parent, self._parent_of(parent.goal.id)
                    if parent is not None and isinstance(parent.law, Loop) and parent.children[0].goal.id == child.goal.id:
                        body = child.goal
                        conds = [p for _, p in node.goal.hyps[len(body.hyps):]]
                        if node.goal.ctx == body.ctx:      # no `bind` in between: the branch is about the state alone
                            finding = dynamic.loop_finding(self, parent.goal, parent.law, law.expr, conds)
                            # every run keeps the invariant: it may still be too weak to be kept from every state
                            # it allows (a fact the step relies on is missing)
                            if finding is None and not any(v.counterexample for v in bad):
                                finding = dynamic.inductive_finding(self, parent.goal, parent.law, law.expr, conds)
                elif isinstance(law, Loop) and any(v.obligation.kind == "init" for v in bad):
                    finding = dynamic.loop_finding(self, node.goal, law, None)
        except Exception:                               # a harness that does not elaborate must never hide the real verdict
            finding = None
        if finding is not None:
            for verdict in bad:
                if verdict.obligation.kind in ("term", "init"):
                    verdict.counterexample = finding.text()
                    break

    def apply(self, goal_id: int, law: Law, lemmas=()) -> Step:
        """Apply ``law`` at ``goal_id``. ``lemmas`` (``HelperLemma`` or their JSON) are proved first; accepted ones stay."""
        node = self.nodes.get(goal_id)
        if node is None:
            return Step(False, "unknown_goal", f"there is no goal {goal_id}")
        if node.law is not None:
            return Step(False, "unknown_goal", f"goal {goal_id} is already solved")
        try:
            helpers = [h if isinstance(h, HelperLemma) else HelperLemma.from_json(h) for h in lemmas]
            expansion = law.expand(node.goal, self._fresh)
        except IllFormed as error:
            return Step(False, "ill_formed", str(error))
        for helper in helpers:
            refused = self._admit(helper)
            if refused is not None:
                status = {"TIMEOUT": "timeout", "ILL_FORMED": "ill_formed"}.get(refused.status, "lemma_unproved")
                return Step(False, status, f"the helper lemma {helper.name} was not accepted", [refused])
        outer = self._step_deadline is None and self.step_budget is not None
        if outer:
            self._step_deadline = time.time() + self.step_budget
        try:
            verdicts = [self._check(ob, f"obl{goal_id}_{k}") for k, ob in enumerate(expansion.obligations)]
        finally:
            if outer:
                self._step_deadline = None
        bad = [v for v in verdicts if not v.proved]
        if bad and all(v.obligation.kind == "exit" and v.status == "UNPROVED" for v in bad):
            # a loop whose invariant does not bound the guard's variable: retry with the bound added (``Loop.bounded``)
            bounded = getattr(law, "bounded", lambda: None)()
            if bounded is not None:
                step = self.apply(goal_id, bounded)
                if step.ok:
                    return step
        if bad and all(v.status in ("UNPROVED", "TIMEOUT") for v in bad):
            # a value by cases, `if c then a else b`, proved by cases: the cases law with the two values (gpt-4.1,
            # 2026-12-28, he_099/he_111: the program GPT-5.4 wrote as `cases` was refused as one term)
            split = _if_split(law)
            if split is not None:
                steps = self.apply_tree(split, goal_id)
                if all(s.ok for s in steps) and not any(c.law is None for c in self.nodes[goal_id].children):
                    return Step(True, "applied", "", steps[0].verdicts, [])
                if self.nodes[goal_id].law is not None:
                    self.retract(goal_id)
        if bad:
            status ={"ILL_FORMED": "ill_formed", "TIMEOUT": "timeout"}.get(bad[0].status, "unproved")
            if any(v.status == "ILL_FORMED" for v in bad):
                status = "ill_formed"
            # a step whose obligation timed out may be false too: the run is as cheap as for an unproved one
            # (gpt-5.4-mini, Verina advanced_42, 2026-11-23: a body false on the first iteration, `minp` kept at 0, timed
            # out and was reported as "may still be true")
            elif status in ("unproved", "timeout") and self.counterexamples:
                self._run_the_loop(node, law, bad)
            return Step(False, status, f"the {law.kind} step is not accepted", verdicts)
        node.law, node.verdicts = law, verdicts
        node.children = [Node(g) for g in expansion.subgoals]
        for child in node.children:
            self.nodes[child.goal.id] = child
        return Step(True, "applied", "", verdicts, list(expansion.subgoals))

    def retract(self, goal_id: int) -> None:
        """Withdraw the law applied at ``goal_id`` and everything derived below it: the goal is open again."""
        node = self.nodes[goal_id]

        def drop(parent: Node):
            for child in parent.children:
                drop(child)
                self.nodes.pop(child.goal.id, None)
            parent.children = []
        drop(node)
        node.law, node.verdicts = None, []

    def apply_tree(self, tree: dict, goal_id: Optional[int] = None) -> List[Step]:
        """Apply a nested derivation ``{"law": ..., "children": [...]}`` from ``goal_id`` (default: the root), depth first.
        Stops at the first step Lean does not accept."""
        goal_id = goal_id if goal_id is not None else self.root.goal.id
        try:
            law = law_from_json(tree)
        except IllFormed as error:
            return [Step(False, "ill_formed", str(error))]
        step = self.apply(goal_id, law, tree.get("lemmas") or ())
        steps = [step]
        if not step.ok:
            return steps
        children = tree.get("children")
        if children is None:                              # no sub-derivation given: the sub-goals stay open
            return steps
        if len(children) > len(step.subgoals):
            steps.append(Step(False, "ill_formed", f"the {law.kind} law leaves {len(step.subgoals)} goals "
                                                   f"but {len(children)} sub-derivations were given"))
            return steps
        for goal, sub in zip(step.subgoals, children):
            steps += self.apply_tree(sub, goal.id)
            if not steps[-1].ok:
                break
        return steps

    def to_tree(self, node: Optional[Node] = None) -> dict:
        node = node or self.root
        if node.law is None:
            return {"law": None}
        return {**node.law.to_json(), "children": [self.to_tree(child) for child in node.children]}

    # --- the finished term ----------------------------------------------------------------------------------------

    def _render(self, node: Node, tactic: Optional[str] = None) -> Rendered:
        if node.law is None:
            raise ValueError(f"goal {node.goal.id} is not solved")
        tactic = tactic or self.tactic
        parts = [self._render(child, tactic) for child in node.children]
        return node.law.render(node.goal, [c.goal for c in node.children], parts, tactic)

    def source(self, library: bool = True) -> str:
        """The Lean file: prelude, loop definitions, the derived subtype value, the plain function, its specification
        theorem. ``library=False`` leaves out the lemma library, for elaborating on top of an environment that has it."""
        task, goal = self.task, self.root.goal
        rendered = self._render(self.root, "refine_auto")
        params = goal.binders()
        call = goal.call()
        function = f"{task.name} {call}"
        statement = task.root_post.replace(HOLE, f"({function})")
        # the cascade is defined once as a tactic, so that each proof site in the file reads ``by refine_auto``.
        # A term that declares its own ``let rec`` (gpt-oss-120b, Verina advanced_24, 2026-11-16) has, inside the derived
        # ``def`` being elaborated, those functions as metavariables, and ``apply auto_N`` refuses a goal holding them
        # ("Expected type must not contain metavariables"); ``exact auto_N x y ...`` with the obligation's own variables
        # unifies them (checked in a fresh process): tried at each proof site before ``refine_auto`` (written at the site,
        # not in the macro, whose hygiene would rename the variables; a site where the names do not fit falls through)
        exacts = [f"(exact {h.name} {m.group(1).strip()})" for h in self.helpers
                  for m in [re.match(r"by\s*\n\s*intro ([^\n]+)\n", h.proof)] if m]
        site = f"by first | {' | '.join(exacts)} | refine_auto" if exacts and "let rec" in rendered.term else None
        if site:
            rendered = dataclasses.replace(rendered, term=rendered.term.replace("by refine_auto", site),
                                           aux=[a.replace("by refine_auto", site) for a in rendered.aux])
        macro = f'macro "refine_auto" : tactic => `(tactic| ({self.tactic}))\n'
        return "\n".join([
            *([self.lemmas] if library else []), task.prelude, self._helper_text(), "", macro, *rendered.aux, "",
            f"set_option maxHeartbeats 1000000 in",
            f"def {task.name}_derived {params} : {goal.spec_type} :=",
            f"  {rendered.term}", "",
            f"def {task.name} {params} : {task.ret} := ({task.name}_derived {call}).val", "",
            f"theorem {task.name}_spec_satisfied {params} :",
            f"    {statement} := ({task.name}_derived {call}).property", "",
            f"#print axioms {task.name}_spec_satisfied", ""])

    def certify(self, run_tests: bool = True) -> Certificate:
        if not self.complete:
            return Certificate(False, [f"{len(self.open_goals())} goals are still open"])
        started = time.time()
        # on top of the session's library environment (the library was proved when it was loaded; ``#print axioms``
        # still follows every dependency), so the ~140k-character library is not elaborated twice more per task; the
        # self-contained file, library included, is what ``source()`` returns and what the fresh-process check compiles
        base = self._library_env()
        source = self.source(library=base is None)
        limit = max(self.timeout, 240.0, self._replay_timeout() or 0)

        def run(text: str):
            if base is None:
                return self.lean.run(text, timeout=limit)
            return self.lean.run(text, timeout=limit, env=base)
        # one command: the term, then the tests (an earlier version compiled the whole file a second time for the tests);
        # messages are told apart by line, so a test that does not run never counts against the term
        prefix = self.task.compat + "\n" if self.task.compat else ""     # the dataset's prelude (e.g. the witness search)
        tests = self.task.test_commands() if run_tests else []
        body = prefix + source
        reply = run(body + ("\n" + "\n".join(tests) if tests else ""))
        self._account("certify", started)
        first_test = body.count("\n") + 2 if tests else 10 ** 9
        errors = [e for e, line in zip(reply.errors, reply.error_lines or [0] * len(reply.errors)) if line < first_test]
        infos = [(i, line) for i, line in zip(reply.infos, reply.info_lines or [0] * len(reply.infos))]
        certificate = Certificate(not errors and not reply.timed_out, errors=errors[:3])
        theorem = f"'{self.task.name}_spec_satisfied'"
        for info in [i for i, line in infos if line < first_test]:
            if theorem not in info:
                continue
            found = PRINT_AXIOMS.search(info)
            if found:
                certificate.axioms = found.group(1)
            elif "does not depend on any axioms" in info:
                certificate.axioms = ""
        if reply.timed_out:
            certificate.errors = ["timeout"]
        if tests and certificate.compiles:
            certificate.tests = len(tests)
            certificate.passed = sum(1 for i, line in infos if line >= first_test and i.strip() == "true")
        certificate.seconds = round(time.time() - started, 2)
        return certificate

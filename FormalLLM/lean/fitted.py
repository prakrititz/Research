"""Lemmas fitted to single tasks: **task-specific, not general**. Used only with ``lspec_run.py --fitted``; every count is
reported with and without them (owner's decision 2026-11-25, HANDOFF_VERINA §8 option 2).

The hand-written derivations of these tasks prove their steps with whole-task lemmas (``lemmas`` in
``exports/all_derivations.json``), which strict gold leaves out because a model never writes proofs. Here they are put
into the prover's helper set at the start of the task (proved by Lean like any helper), so the prover can use them on
the hand-written steps and on a model's steps alike. A model's step is helped only where its obligation is one these
lemmas close: they are fitted to the task, not to its derivation's exact wording, but they say nothing about other tasks.
"""
import json
import os
from functools import lru_cache
import re
from typing import Dict, List, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

#: tasks whose hand-written derivation needs a whole-task lemma (strict gold fails them: HANDOFF_VERINA §10)
FROM_DERIVATIONS = ("verina_advanced_10", "verina_basic_27", "verina_basic_102", "verina_basic_104")


@lru_cache(maxsize=None)
def _trees() -> Dict[str, dict]:
    with open(os.path.join(ROOT, "exports", "all_derivations.json"), encoding="utf8") as handle:
        merged = json.load(handle)
    return {k: v for dataset in merged.values() for k, v in dataset.items()}


def _walk(tree, out: List[dict]) -> List[dict]:
    if isinstance(tree, dict):
        out.extend(lemma for lemma in tree.get("lemmas") or () if lemma.get("name") not in {x["name"] for x in out})
        for child in tree.get("children") or ():
            _walk(child, out)
    return out


#: advanced_79 with the first pair written ``(...).find? (fun p => true)``, not ``.head?`` and without the ``match``
#: (gpt-5.4-mini, 2026-11-29: its first step, unproved): the same proof after ``find? (fun _ => true) = head?``
TAC79_FIND = r"""unfold twoSum_postcond; (try unfold twoSum_precond at *); dsimp only
  have hft : ∀ (l : List (Nat × Nat)), l.find? (fun _ => true) = l.head? := fun l => by cases l <;> rfl
  rw [hft]
  split
  · rename_i hH2
    apply fit79_post_none
    intro i j hij hj hsum
    simp only [List.head?_eq_none_iff, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, List.mem_range'] at hH2
    have := hH2 i (by omega) j ⟨j - (i + 1), by omega, by omega⟩
    simp_all
  · rename_i i j hq
    obtain ⟨l1, a, l2, hsplit, hpre, hhead⟩ := fit79_head_flatMap _ _ _ hq
    obtain ⟨rfl, ha⟩ := fit79_range_split _ _ _ _ hsplit
    simp only [List.head?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hhead
    obtain ⟨j', hj', rfl, rfl⟩ := hhead
    obtain ⟨h1, h2, h3, h4⟩ := fit79_filter_range'_head _ _ _ _ hj'
    have hsum : nums[a]! + nums[j']! = target := by simpa using h3
    refine ⟨by omega, by omega, hsum, (fit79_post_some nums target a j' (by omega) (by omega) ?_ ?_)⟩
    · intro i' j'' hi' hij' hj' heq
      have := hpre i' (by simpa using hi')
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range'] at this
      have := this j'' ⟨j'' - (i' + 1), by omega, by omega⟩
      simp_all
    · intro j'' hj1 hj2 heq
      have := h4 j'' (by omega) hj2
      simp_all"""

#: lemmas written for one task (Lean ``theorem`` text) and the tactics that use them: (a regex the obligation's statement
#: must match, the tactic). Verina advanced_79 (gpt-oss-120b's whole-solution term, 2026-11-17: the first pair as the
#: ``head?`` of a ``flatMap`` over the indices, unproved four times): the head of a ``flatMap`` comes from the first
#: index whose part is not empty; the head of a ``filter`` over ``range'`` is its first hit; the spec's ``zipIdx``/
#: ``take``/``drop`` "no earlier pair" in index form. Checked in Lean on the model's own obligation (147 s).
WRITTEN: Dict[str, Tuple[str, List[Tuple[str, str]]]] = {
    "verina_advanced_79": (r"""theorem fit79_head_flatMap {α β : Type} (F : α → List β) (l : List α) (b : β)
    (h : (l.flatMap F).head? = some b) :
    ∃ (l1 : List α) (a : α) (l2 : List α), l = l1 ++ a :: l2 ∧ (∀ x ∈ l1, F x = []) ∧ (F a).head? = some b := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : F a = []
    · rw [List.flatMap_cons, ha, List.nil_append] at h
      obtain ⟨l1, a', l2, rfl, h1, h2⟩ := ih h
      refine ⟨a :: l1, a', l2, rfl, ?_, h2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact h1 x hx
    · refine ⟨[], a, t, rfl, by simp, ?_⟩
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ ha] at h
      exact h

theorem fit79_range_split (n a : Nat) (l1 l2 : List Nat) (h : List.range n = l1 ++ a :: l2) :
    l1 = List.range a ∧ a < n := by
  have hl : l1.length < n := by
    have := congrArg List.length h; simp at this; omega
  have ha : a = l1.length := by
    have h2 := congrArg (fun l => l[l1.length]?) h
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h2
    rw [List.getElem?_range hl] at h2
    exact (Option.some.inj h2).symm
  subst ha
  refine ⟨?_, hl⟩
  have h3 := congrArg (List.take l1.length) h
  rw [List.take_range, List.take_left' rfl] at h3
  rw [Nat.min_eq_left (Nat.le_of_lt hl)] at h3
  exact h3.symm

theorem fit79_post_none (nums : List Int) (target : Int)
    (h : ∀ i j, i < j → j < nums.length → nums[i]! + nums[j]! ≠ target) :
    List.Pairwise (· + · ≠ target) nums := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have := h a b hab hb
  rwa [getElem!_pos nums a ha, getElem!_pos nums b hb] at this

theorem fit79_post_some (nums : List Int) (target : Int) (i j : Nat) (hij : i < j) (hj : j < nums.length)
    (hfirst : ∀ i' j', i' < i → i' < j' → j' < nums.length → nums[i']! + nums[j']! ≠ target)
    (hsmall : ∀ j', i < j' → j' < j → nums[i]! + nums[j']! ≠ target) :
    ((nums.take i).zipIdx.all (fun ⟨a, i'⟩ => (nums.drop (i' + 1)).all (fun b => a + b ≠ target))) = true ∧
    (((nums.drop (i + 1)).take (j - i - 1)).all (fun b => nums[i]! + b ≠ target)) = true := by
  constructor
  · simp only [List.all_eq_true, decide_eq_true_eq]
    intro p hp
    obtain ⟨a, i'⟩ := p
    rw [List.mem_zipIdx_iff_getElem?] at hp
    simp only [List.getElem?_take] at hp
    split at hp
    · rename_i hi'
      intro b hb
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
      simp only [List.length_drop] at hm
      have := hfirst i' (i' + 1 + m) hi' (by omega) (by omega)
      rw [List.getElem_drop]
      rw [getElem!_pos nums i' (by omega), getElem!_pos nums _ (by omega)] at this
      rw [List.getElem?_eq_getElem (by omega)] at hp
      simp only [Option.some.injEq] at hp
      rw [← hp]; exact this
    · simp at hp
  · simp only [List.all_eq_true, decide_eq_true_eq]
    intro b hb
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
    simp only [List.length_take, List.length_drop] at hm
    have := hsmall (i + 1 + m) (by omega) (by omega)
    rw [List.getElem_take, List.getElem_drop]
    rw [getElem!_pos nums (i + 1 + m) (by omega)] at this
    exact this

theorem fit79_filter_range'_head (P : Nat → Bool) (k s j : Nat) (h : ((List.range' s k).filter P).head? = some j) :
    s ≤ j ∧ j < s + k ∧ P j = true ∧ ∀ j', s ≤ j' → j' < j → P j' = false := by
  induction k generalizing s with
  | zero => simp at h
  | succ k ih =>
    rw [List.range'_succ, List.filter_cons] at h
    by_cases hp : P s = true
    · rw [if_pos hp] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, hp, fun j' h1 h2 => absurd h2 (by omega)⟩
    · rw [if_neg hp] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (s + 1) h
      refine ⟨by omega, by omega, h3, fun j' hj1 hj2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · simpa using hp
      · exact h4 j' (by omega) hj2
""", [(r"flatMap[\s\S]*\.head\?", r"""unfold twoSum_postcond; (try unfold twoSum_precond at *); dsimp only
  split
  · rename_i hH
    split at hH
    · rename_i hH2
      apply fit79_post_none
      intro i j hij hj hsum
      simp only [List.head?_eq_none_iff, List.flatMap_eq_nil_iff, List.mem_range, List.map_eq_nil_iff,
        List.filter_eq_nil_iff, List.mem_range'] at hH2
      have := hH2 i (by omega) j ⟨j - (i + 1), by omega, by omega⟩
      simp_all
    · simp at hH
  · rename_i i j hH
    split at hH
    · simp at hH
    · rename_i q hq
      simp only [Option.some.injEq] at hH
      subst hH
      obtain ⟨l1, a, l2, hsplit, hpre, hhead⟩ := fit79_head_flatMap _ _ _ hq
      obtain ⟨rfl, ha⟩ := fit79_range_split _ _ _ _ hsplit
      simp only [List.head?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hhead
      obtain ⟨j', hj', rfl, rfl⟩ := hhead
      obtain ⟨h1, h2, h3, h4⟩ := fit79_filter_range'_head _ _ _ _ hj'
      have hsum : nums[a]! + nums[j']! = target := by simpa using h3
      refine ⟨by omega, by omega, hsum, (fit79_post_some nums target a j' (by omega) (by omega) ?_ ?_)⟩
      · intro i' j'' hi' hij' hj' heq
        have := hpre i' (by simpa using hi')
        simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range'] at this
        have := this j'' ⟨j'' - (i' + 1), by omega, by omega⟩
        simp_all
      · intro j'' hj1 hj2 heq
        have := h4 j'' (by omega) hj2
        simp_all"""), (r"flatMap[\s\S]*\.find\?", TAC79_FIND)]),
}


def _theorems(text: str) -> List[dict]:
    """``theorem name binders : statement := by <proof>`` -> helper lemmas (``∀ binders, statement``, ``intro`` first)."""
    out = []
    for block in re.split(r"\n(?=theorem )", text.strip()):
        head, _, proof = block.partition(" := by\n")
        name, _, rest = head[len("theorem "):].partition(" ")
        depth, cut = 0, None
        for k, ch in enumerate(rest):                  # the binders end at the first `:` outside brackets
            depth += ch in "({[⟨"
            depth -= ch in ")}]⟩"
            if ch == ":" and depth == 0:
                cut = k
                break
        binders, statement = " ".join(rest[:cut].split()), " ".join(rest[cut + 1:].split())
        names = [n for group in re.findall(r"[({]([^:(){}]+):", binders) for n in group.split()]
        intro = "  intro " + " ".join(names) + "\n" if names else ""
        out.append({"name": name, "statement": f"∀ {binders}, {statement}" if binders else statement,
                    "proof": "by\n" + intro + proof.rstrip()})
    return out


def tactics_for(task_id: str, statement: str) -> List[str]:
    """The fitted tactics of ``task_id`` whose pattern the obligation's statement matches."""
    return [tactic for pattern, tactic in WRITTEN.get(task_id, ("", []))[1] if re.search(pattern, statement)]


def lemmas_for(task_id: str) -> List[dict]:
    """The fitted lemmas of ``task_id`` (engine form: Lean statement and proof), in the order they depend on each other."""
    found = _walk(_trees()[task_id], []) if task_id in FROM_DERIVATIONS and task_id in _trees() else []
    if task_id in WRITTEN:
        found += _theorems(WRITTEN[task_id][0])
    return found


def admit(derivation, task_id: str) -> List[str]:
    """Prove the task's fitted lemmas into ``derivation``'s helper set; the names that Lean accepted."""
    from FormalLLM.lean.engine import HelperLemma
    accepted = []
    for data in lemmas_for(task_id):
        if derivation._admit(HelperLemma.from_json(data)) is None:
            accepted.append(data["name"])
    derivation.fitted_task = task_id          # ``Derivation._shape_tactics`` then adds the task's fitted tactics
    return accepted

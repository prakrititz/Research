import Mathlib
import LeanEnv.RefineLib
namespace Array
def mkArray {α : Type} (n : Nat) (v : α) : Array α := Array.replicate n v
end Array
namespace Std.HashSet
def empty {α : Type} [BEq α] [Hashable α] : Std.HashSet α := {}
end Std.HashSet
syntax "pre_wit_search" : tactic
macro_rules
  | `(tactic| pre_wit_search) => `(tactic| first
      | decide
      | (refine ⟨?_, ?_⟩ <;> pre_wit_search)
      | (refine ⟨0, ?_⟩; pre_wit_search) | (refine ⟨1, ?_⟩; pre_wit_search) | (refine ⟨2, ?_⟩; pre_wit_search)
      | (refine ⟨3, ?_⟩; pre_wit_search) | (refine ⟨4, ?_⟩; pre_wit_search) | (refine ⟨5, ?_⟩; pre_wit_search))
@[reducible]
def twoSum_precond (nums : List Int) (target : Int) : Prop :=
  True

@[reducible]
def twoSum_postcond (nums : List Int) (target : Int) (result: Option (Nat × Nat)) (h_precond : twoSum_precond (nums) (target)) : Prop :=
    match result with
    | none => List.Pairwise (· + · ≠ target) nums
    | some (i, j) =>
        i < j ∧
        j < nums.length ∧
        nums[i]! + nums[j]! = target ∧
        -- Lexicographically first: no valid pair (i', j') with i' < i exists
        (nums.take i).zipIdx.all (fun ⟨a, i'⟩ =>
          (nums.drop (i' + 1)).all (fun b => a + b ≠ target)) ∧
        -- For this i, j is the smallest valid partner
        ((nums.drop (i + 1)).take (j - i - 1)).all (fun b => nums[i]! + b ≠ target)

set_option maxHeartbeats 400000 in
theorem fit79_head_flatMap : ∀ {α β : Type} (F : α → List β) (l : List α) (b : β) (h : (l.flatMap F).head? = some b), ∃ (l1 : List α) (a : α) (l2 : List α), l = l1 ++ a :: l2 ∧ (∀ x ∈ l1, F x = []) ∧ (F a).head? = some b := by
  intro α β F l b h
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

set_option maxHeartbeats 400000 in
theorem fit79_range_split : ∀ (n a : Nat) (l1 l2 : List Nat) (h : List.range n = l1 ++ a :: l2), l1 = List.range a ∧ a < n := by
  intro n a l1 l2 h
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

set_option maxHeartbeats 400000 in
theorem fit79_post_none : ∀ (nums : List Int) (target : Int) (h : ∀ i j, i < j → j < nums.length → nums[i]! + nums[j]! ≠ target), List.Pairwise (· + · ≠ target) nums := by
  intro nums target h
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have := h a b hab hb
  rwa [getElem!_pos nums a ha, getElem!_pos nums b hb] at this

set_option maxHeartbeats 400000 in
theorem fit79_post_some : ∀ (nums : List Int) (target : Int) (i j : Nat) (hij : i < j) (hj : j < nums.length) (hfirst : ∀ i' j', i' < i → i' < j' → j' < nums.length → nums[i']! + nums[j']! ≠ target) (hsmall : ∀ j', i < j' → j' < j → nums[i]! + nums[j']! ≠ target), ((nums.take i).zipIdx.all (fun ⟨a, i'⟩ => (nums.drop (i' + 1)).all (fun b => a + b ≠ target))) = true ∧ (((nums.drop (i + 1)).take (j - i - 1)).all (fun b => nums[i]! + b ≠ target)) = true := by
  intro nums target i j hij hj hfirst hsmall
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

set_option maxHeartbeats 400000 in
theorem fit79_filter_range'_head : ∀ (P : Nat → Bool) (k s j : Nat) (h : ((List.range' s k).filter P).head? = some j), s ≤ j ∧ j < s + k ∧ P j = true ∧ ∀ j', s ≤ j' → j' < j → P j' = false := by
  intro P k s j h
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

set_option maxHeartbeats 400000 in
theorem auto_5_obl1_0_s0 : ∀ (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target), twoSum_postcond nums target (let n := nums.length; match ((List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (fun j => (nums[i]! + nums[j]!) == target)).map (fun j => (i, j)))).head? with | none => none | some p => some p) h_precond := by
  intro nums target h_precond
  unfold twoSum_postcond; (try unfold twoSum_precond at *); dsimp only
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
        simp_all


macro "refine_auto" : tactic => `(tactic| (first | (apply fit79_head_flatMap; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply fit79_range_split; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply fit79_post_none; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply fit79_post_some; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply fit79_filter_range'_head; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply auto_5_obl1_0_s0; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply fit79_head_flatMap; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply fit79_range_split; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply fit79_post_none; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply fit79_post_some; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply fit79_filter_range'_head; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply auto_5_obl1_0_s0; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply fit79_head_flatMap <;> simp_all; done) | (apply fit79_range_split <;> simp_all; done) | (apply fit79_post_none <;> simp_all; done) | (apply fit79_post_some <;> simp_all; done) | (apply fit79_filter_range'_head <;> simp_all; done) | (apply auto_5_obl1_0_s0 <;> simp_all; done) | (grind [fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0] <;> grind [fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, fit79_head_flatMap, fit79_range_split, fit79_post_none, fit79_post_some, fit79_filter_range'_head, auto_5_obl1_0_s0]; norm_num; done) | lib_apply | ((try intros); (try unfold twoSum_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide))))


set_option maxHeartbeats 1000000 in
def twoSum_derived (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) : { ρ : Option (Nat × Nat) // twoSum_postcond nums target ρ h_precond } :=
  ⟨(let n := nums.length; match ((List.range n).flatMap (fun i => ((List.range' (i + 1) (n - (i + 1))).filter (fun j => (nums[i]! + nums[j]!) == target)).map (fun j => (i, j)))).head? with | none => none | some p => some p), by refine_auto⟩

def twoSum (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) : Option (Nat × Nat) := (twoSum_derived nums target h_precond).val

theorem twoSum_spec_satisfied (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (twoSum nums target h_precond) h_precond := (twoSum_derived nums target h_precond).property

#print axioms twoSum_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((twoSum ([2, 7, 11, 15]) (9) (by first | native_decide | trivial | (norm_num [twoSum_precond]; done) | (simp [twoSum_precond]; done) | decide | omega | (unfold twoSum_precond; pre_wit_search)))) == (some (0, 1)))
set_option maxHeartbeats 2000000 in
#eval (((twoSum ([3, 2, 4]) (6) (by first | native_decide | trivial | (norm_num [twoSum_precond]; done) | (simp [twoSum_precond]; done) | decide | omega | (unfold twoSum_precond; pre_wit_search)))) == (some (1, 2)))
set_option maxHeartbeats 2000000 in
#eval (((twoSum ([3, 3]) (6) (by first | native_decide | trivial | (norm_num [twoSum_precond]; done) | (simp [twoSum_precond]; done) | decide | omega | (unfold twoSum_precond; pre_wit_search)))) == (some (0, 1)))
set_option maxHeartbeats 2000000 in
#eval (((twoSum ([1, 2, 3]) (7) (by first | native_decide | trivial | (norm_num [twoSum_precond]; done) | (simp [twoSum_precond]; done) | decide | omega | (unfold twoSum_precond; pre_wit_search)))) == (none))
set_option maxHeartbeats 2000000 in
#eval (((twoSum ([0, 4, 3, 0]) (0) (by first | native_decide | trivial | (norm_num [twoSum_precond]; done) | (simp [twoSum_precond]; done) | decide | omega | (unfold twoSum_precond; pre_wit_search)))) == (some (0, 3)))

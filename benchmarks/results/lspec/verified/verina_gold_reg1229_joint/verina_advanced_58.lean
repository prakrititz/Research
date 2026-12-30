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
@[reducible, simp]
def nthUglyNumber_precond (n : Nat) : Prop :=
  n > 0

def divideOut : Nat → Nat → Nat
  | n, p =>
    if h : p > 1 ∧ n > 0 ∧ n % p = 0 then
      have : n / p < n := by
        apply Nat.div_lt_self
        · exact h.2.1  -- n > 0
        · exact Nat.lt_of_succ_le (Nat.succ_le_of_lt h.1)  -- 1 < p, so 2 ≤ p
      divideOut (n / p) p
    else n
termination_by n p => n

def isUgly (x : Nat) : Bool :=
  if x = 0 then
    false
  else
    let n1 := divideOut x 2
    let n2 := divideOut n1 3
    let n3 := divideOut n2 5
    n3 = 1

@[reducible, simp]
def nthUglyNumber_postcond (n : Nat) (result: Nat) (h_precond : nthUglyNumber_precond (n)) : Prop :=
  isUgly result = true ∧
  ((List.range (result)).filter (fun i => isUgly i)).length = n - 1

set_option maxHeartbeats 400000 in
theorem auto_0_obl1_3_s8 : ∀ (n : Nat) (x : Nat) (c : Nat) (h_precond : nthUglyNumber_precond n) (h1i : ((x ≤ (2 ^ (n - 1))) ∧ ((c = ((List.range x).filter (fun i => isUgly i)).length) ∧ (c < n)))) (h1g : ¬ ((x < (2 ^ (n - 1))) ∧ (¬ (((isUgly x) = true) ∧ ((c + 1) = n))))), nthUglyNumber_postcond n (x) h_precond := by
  intro n x c h_precond h1i h1g
  have divideOut_one : ∀ (p : Nat), divideOut 1 p = 1 := by
    intro p
    unfold divideOut; split
    · rename_i h; exfalso; have := h.2.2; have := h.1; rw [Nat.one_mod_eq_zero_iff] at *; omega
    · rfl
  have divideOut_pow2 : ∀ (k : Nat), divideOut (2 ^ k) 2 = 1 := by
    intro k
    induction k with
    | zero => exact divideOut_one 2
    | succ k ih =>
      unfold divideOut
      rw [dif_pos ⟨by norm_num, by positivity, by rw [Nat.pow_succ]; simp⟩]
      have e : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      simp only [e]; exact ih
  have isUgly_pow2 : ∀ (k : Nat), isUgly (2 ^ k) = true := by
    intro k
    unfold isUgly
    rw [if_neg (by positivity)]
    simp only [divideOut_pow2, divideOut_one]; rfl
  have ugly_count_ge : ∀ (m : Nat), m ≤ ((List.range (2 ^ m)).filter (fun i => isUgly i)).length := by
    intro m
    have hsub : ((List.range m).map (fun k => 2 ^ k)) ⊆ (List.range (2 ^ m)).filter (fun i => isUgly i) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      rw [List.mem_filter, List.mem_range]
      exact ⟨Nat.pow_lt_pow_right (by norm_num) hk, isUgly_pow2 k⟩
    have hnd : ((List.range m).map (fun k => 2 ^ k)).Nodup :=
      (List.nodup_range).map (fun a b h => Nat.pow_right_injective (le_refl 2) h)
    have := (List.subperm_of_subset hnd hsub).length_le
    simpa using this
  unfold nthUglyNumber_postcond; unfold nthUglyNumber_precond at h_precond
  obtain ⟨hx, hc, hlt⟩ := h1i
  by_cases hg : x < 2 ^ (n - 1)
  · have h2 : isUgly x = true ∧ c + 1 = n := by
      by_contra hne; exact h1g ⟨hg, hne⟩
    exact ⟨h2.1, by omega⟩
  · have hxe : x = 2 ^ (n - 1) := by omega
    have hge := ugly_count_ge (n - 1)
    rw [← hxe] at hge
    exact ⟨hxe ▸ isUgly_pow2 (n - 1), by omega⟩


macro "refine_auto" : tactic => `(tactic| (first | ((with_reducible apply auto_0_obl1_3_s8); all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply auto_0_obl1_3_s8; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply auto_0_obl1_3_s8; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply auto_0_obl1_3_s8 <;> simp_all; done) | (grind [auto_0_obl1_3_s8]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8] <;> grind [auto_0_obl1_3_s8]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8]; norm_num; done) | lib_apply | ((try intros); (try unfold nthUglyNumber_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8, divideOut, isUgly]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s8, divideOut, isUgly] <;> omega) | (simp only [divideOut, isUgly] at * <;> grind)))))

def loop1 (n : Nat) (h_precond : nthUglyNumber_precond n) (x : Nat) (c : Nat) (h1i : ((x ≤ (2 ^ (n - 1))) ∧ ((c = ((List.range x).filter (fun i => isUgly i)).length) ∧ (c < n)))) : { ρ : Nat // nthUglyNumber_postcond n ρ h_precond } :=
  if h1g : ((x < (2 ^ (n - 1))) ∧ (¬ (((isUgly x) = true) ∧ ((c + 1) = n)))) then
    match (⟨((x + 1, if (isUgly x) = true then c + 1 else c)), by refine_auto⟩ : { ρ : Nat × Nat // (fun (x : Nat) (c : Nat) => (x ≤ (2 ^ (n - 1))) ∧ ((c = ((List.range x).filter (fun i => isUgly i)).length) ∧ (c < n))) (ρ).1 (ρ).2 ∧ (fun (x : Nat) (c : Nat) => (2 ^ (n - 1)) - x) (ρ).1 (ρ).2 < ((2 ^ (n - 1)) - x) }) with
    | ⟨(x', c'), h1b⟩ => loop1 n h_precond x' c' h1b.1
  else ⟨(x), by refine_auto⟩
termination_by (2 ^ (n - 1)) - x
decreasing_by
  all_goals (try simp_wf)
  all_goals (first | exact h1b.2 | omega)


set_option maxHeartbeats 1000000 in
def nthUglyNumber_derived (n : Nat) (h_precond : nthUglyNumber_precond n) : { ρ : Nat // nthUglyNumber_postcond n ρ h_precond } :=
  (loop1 n h_precond (0) (0) (by refine_auto))

def nthUglyNumber (n : Nat) (h_precond : nthUglyNumber_precond n) : Nat := (nthUglyNumber_derived n h_precond).val

theorem nthUglyNumber_spec_satisfied (n : Nat) (h_precond : nthUglyNumber_precond n) :
    nthUglyNumber_postcond n (nthUglyNumber n h_precond) h_precond := (nthUglyNumber_derived n h_precond).property

#print axioms nthUglyNumber_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((nthUglyNumber (1) (by first | native_decide | trivial | (norm_num [nthUglyNumber_precond]; done) | (simp [nthUglyNumber_precond]; done) | decide | omega | (unfold nthUglyNumber_precond; pre_wit_search)))) == (1))
set_option maxHeartbeats 2000000 in
#eval (((nthUglyNumber (10) (by first | native_decide | trivial | (norm_num [nthUglyNumber_precond]; done) | (simp [nthUglyNumber_precond]; done) | decide | omega | (unfold nthUglyNumber_precond; pre_wit_search)))) == (12))
set_option maxHeartbeats 2000000 in
#eval (((nthUglyNumber (15) (by first | native_decide | trivial | (norm_num [nthUglyNumber_precond]; done) | (simp [nthUglyNumber_precond]; done) | decide | omega | (unfold nthUglyNumber_precond; pre_wit_search)))) == (24))
set_option maxHeartbeats 2000000 in
#eval (((nthUglyNumber (5) (by first | native_decide | trivial | (norm_num [nthUglyNumber_precond]; done) | (simp [nthUglyNumber_precond]; done) | decide | omega | (unfold nthUglyNumber_precond; pre_wit_search)))) == (5))
set_option maxHeartbeats 2000000 in
#eval (((nthUglyNumber (7) (by first | native_decide | trivial | (norm_num [nthUglyNumber_precond]; done) | (simp [nthUglyNumber_precond]; done) | decide | omega | (unfold nthUglyNumber_precond; pre_wit_search)))) == (8))

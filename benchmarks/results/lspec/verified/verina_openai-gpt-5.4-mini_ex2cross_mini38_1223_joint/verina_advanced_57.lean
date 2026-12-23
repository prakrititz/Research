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
def nextGreaterElement_precond (nums1 : List Int) (nums2 : List Int) : Prop :=
  List.Nodup nums1 ∧
  List.Nodup nums2 ∧
  nums1.all (fun x => x ∈ nums2)

@[reducible]
def nextGreaterElement_postcond (nums1 : List Int) (nums2 : List Int) (result: List Int) (h_precond : nextGreaterElement_precond (nums1) (nums2)) : Prop :=
  result.length = nums1.length ∧

  (List.range nums1.length |>.all (fun i =>
    let val := nums1[i]!
    let resultVal := result[i]!

    let j := nums2.findIdx? (fun x => x == val)
    match j with
    | none => false
    | some idx =>
      let nextGreater := (List.range (nums2.length - idx - 1)).find? (fun k =>
        let pos := idx + k + 1
        nums2[pos]! > val
      )

      match nextGreater with
      | none => resultVal = -1
      | some offset => resultVal = nums2[idx + offset + 1]!
  )) ∧
  (result.all (fun val =>
    val = -1 ∨ val ∈ nums2
  ))

set_option maxHeartbeats 400000 in
theorem auto_0_obl1_0_s6 : ∀ (nums1 : List Int) (nums2 : List Int) (h_precond : nextGreaterElement_precond nums1 nums2), nextGreaterElement_postcond nums1 nums2 (nums1.map (fun val => let j := nums2.findIdx? (fun x => x == val); match j with | none => -1 | some idx => let nextGreater := (List.range ((nums2.length - idx) - 1)).find? (fun k => let pos := (idx + k) + 1; nums2[pos]! > val); match nextGreater with | none => -1 | some offset => nums2[(idx + offset) + 1]!)) h_precond := by
  intro nums1 nums2 h_precond
  unfold nextGreaterElement_postcond; unfold nextGreaterElement_precond at h_precond
  obtain ⟨_, _, hall⟩ := h_precond
  simp only [List.all_eq_true, decide_eq_true_eq] at hall
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.all_eq_true, List.mem_range]; intro i hi
    have hv : nums1[i] ∈ nums2 := hall _ (List.getElem_mem hi)
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, gt_iff_lt]
    generalize hval : nums1[i] = val at hv ⊢
    cases hj : nums2.findIdx? (fun x => x == val) with
    | none =>
      exfalso; rw [List.findIdx?_eq_none_iff] at hj; have := hj val hv; simp at this
    | some idx =>
      (try dsimp only)
      rcases Option.eq_none_or_eq_some (List.find? (fun x => decide (val < nums2[idx + x + 1]?.getD 0)) (List.range (nums2.length - idx - 1))) with hn | ⟨off, hn⟩ <;> simp [hn]
  · simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨val, hval, rfl⟩
    split
    · simp
    · rename_i idx _
      split
      · simp
      · rename_i off hoff
        right
        have hm := List.mem_of_find?_eq_some hoff
        rw [List.mem_range] at hm
        rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _


macro "refine_auto" : tactic => `(tactic| (first | ((with_reducible apply auto_0_obl1_0_s6); all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply auto_0_obl1_0_s6; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply auto_0_obl1_0_s6; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply auto_0_obl1_0_s6 <;> simp_all; done) | (grind [auto_0_obl1_0_s6]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6] <;> grind [auto_0_obl1_0_s6]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_0_s6]; norm_num; done) | lib_apply | ((try intros); (try unfold nextGreaterElement_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide))))


set_option maxHeartbeats 1000000 in
def nextGreaterElement_derived (nums1 : List Int) (nums2 : List Int) (h_precond : nextGreaterElement_precond nums1 nums2) : { ρ : List Int // nextGreaterElement_postcond nums1 nums2 ρ h_precond } :=
  ⟨(nums1.map (fun val => let j := nums2.findIdx? (fun x => x == val); match j with | none => -1 | some idx => let nextGreater := (List.range ((nums2.length - idx) - 1)).find? (fun k => let pos := (idx + k) + 1; nums2[pos]! > val); match nextGreater with | none => -1 | some offset => nums2[(idx + offset) + 1]!)), by refine_auto⟩

def nextGreaterElement (nums1 : List Int) (nums2 : List Int) (h_precond : nextGreaterElement_precond nums1 nums2) : List Int := (nextGreaterElement_derived nums1 nums2 h_precond).val

theorem nextGreaterElement_spec_satisfied (nums1 : List Int) (nums2 : List Int) (h_precond : nextGreaterElement_precond nums1 nums2) :
    nextGreaterElement_postcond nums1 nums2 (nextGreaterElement nums1 nums2 h_precond) h_precond := (nextGreaterElement_derived nums1 nums2 h_precond).property

#print axioms nextGreaterElement_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([4, 1, 2]) ([1, 3, 4, 2]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([-1, 3, -1]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([2, 4]) ([1, 2, 3, 4]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([3, -1]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([1]) ([1, 2]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([2]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([5]) ([5, 4, 3, 2, 1]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([-1]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([1, 3, 5, 2, 4]) ([6, 5, 4, 3, 2, 1]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([-1, -1, -1, -1, -1]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([1, 2, 3]) ([3, 2, 1, 4]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([4, 4, 4]))
set_option maxHeartbeats 2000000 in
#eval (((nextGreaterElement ([4, 3, 2, 1]) ([4, 3, 2, 1]) (by first | native_decide | trivial | (norm_num [nextGreaterElement_precond]; done) | (simp [nextGreaterElement_precond]; done) | decide | omega | (unfold nextGreaterElement_precond; pre_wit_search)))) == ([-1, -1, -1, -1]))

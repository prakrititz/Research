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
def findFirstRepeatedChar_precond (s : String) : Prop :=
  True

@[reducible, simp]
def findFirstRepeatedChar_postcond (s : String) (result: Option Char) (h_precond : findFirstRepeatedChar_precond (s)) :=
  let cs := s.toList
  match result with
  | some c =>
    let secondIdx := cs.zipIdx.findIdx (fun (x, i) => x = c && i ≠ cs.idxOf c)
    -- Exists repeated char
    cs.count c ≥ 2 ∧
    -- There is no other repeated char before the found one
    List.Pairwise (· ≠ ·) (cs.take secondIdx)
  | none =>
    -- There is no repeated char
    List.Pairwise (· ≠ ·) cs

set_option maxHeartbeats 400000 in
theorem idxOf_le_of_getElem_c : ∀ (s : List Char) (k : Nat) (a : Char), s[k]? = some a → s.idxOf a ≤ k := by
  intro s k a h
  induction s generalizing k with
  | nil => simp at h
  | cons x t ih =>
    rcases k with _ | k
    · simp at h; subst h; simp
    · simp at h
      by_cases hxa : x = a
      · subst hxa; simp
      · have := ih k h
        simp [List.idxOf_cons, hxa]; omega

set_option maxHeartbeats 400000 in
theorem nodup_of_no_rep : ∀ (cs : List Char) (n : Nat), n ≤ cs.length → (∀ i, i < n → cs[i]! ∉ cs.take i) → List.Pairwise (· ≠ ·) (cs.take n) := by
  intro cs n hn h
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_take] at ha hb
  rw [List.getElem_take, List.getElem_take]
  intro heq
  have hbn : b < n := by omega
  apply h b hbn
  rw [getElem!_pos cs b (by omega)]
  rw [← heq]
  exact List.mem_iff_getElem.mpr ⟨a, by simp; omega, by simp⟩

set_option maxHeartbeats 400000 in
theorem rep27 : ∀ (s : String) (h : findFirstRepeatedChar_precond s), findFirstRepeatedChar_postcond s (match (List.range s.toList.length).find? (fun i => decide (s.toList[i]! ∈ s.toList.take i)) with | none => none | some i => some s.toList[i]!) h := by
  intro s h
  unfold findFirstRepeatedChar_postcond
  dsimp only
  generalize s.toList = cs
  cases hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) with
  | none =>
    show List.Pairwise (· ≠ ·) cs
    have hnone := List.find?_eq_none.mp hf
    have := nodup_of_no_rep cs cs.length (le_refl _) (fun i hi => by
      have := hnone i (List.mem_range.mpr hi)
      simpa using this)
    simpa using this
  | some i =>
    show _ ∧ _
    obtain ⟨hp0, k, hk, hki, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
    simp only [List.getElem_range] at hki hbefore
    subst hki
    have hi : k < cs.length := by simpa using hk
    have hp : cs[k]! ∈ cs.take k := by simpa using hp0
    have hmin : ∀ j, j < k → cs[j]! ∉ cs.take j := by
      intro j hj hmem
      have := hbefore j (by omega)
      have h' : decide (cs[j]! ∈ cs.take j) = true := decide_eq_true hmem
      rw [h'] at this
      simp at this
    have hnd := nodup_of_no_rep cs k (by omega) hmin
    obtain ⟨c, hcs⟩ : ∃ c, cs[k]? = some c := ⟨cs[k], List.getElem?_eq_getElem hi⟩
    have hck : cs[k]! = c := by
      rw [getElem!_pos cs k hi]
      have := hcs; rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    have hckk : cs[k] = c := by
      have := hcs; rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    rw [hck] at hp ⊢
    have hp1 : cs.idxOf c < k := by
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hp
      have hj' : j < k := by simp at hj; omega
      have hjs : j < cs.length := by omega
      have h1 : cs[j]? = some c := by
        rw [List.getElem?_eq_getElem hjs]; simp at hjc; simp [hjc]
      have := idxOf_le_of_getElem_c cs j c h1
      omega
    have hidx : cs.zipIdx.findIdx (fun (x, i) => x = c && i ≠ cs.idxOf c) = k := by
      rw [List.findIdx_eq (by simpa using hi)]
      constructor
      · simp only [List.getElem_zipIdx, hckk]
        simp; omega
      · intro j hj
        simp only [List.getElem_zipIdx]
        have hjl : j < cs.length := by omega
        by_cases hc : cs[j] = c
        · have hcj : cs[j]? = some c := by rw [List.getElem?_eq_getElem hjl, hc]
          have hpj : j = cs.idxOf c := by
            rcases lt_trichotomy j (cs.idxOf c) with h | h | h
            · have hle := idxOf_le_of_getElem_c cs j c hcj
              omega
            · exact h
            · exfalso
              have hpl : cs.idxOf c < cs.length := by omega
              have hcp : cs[cs.idxOf c]'hpl = c := List.getElem_idxOf hpl
              have := List.pairwise_iff_getElem.mp hnd (cs.idxOf c) j (by simp; omega) (by simp; omega) h
              simp only [List.getElem_take] at this
              apply this
              rw [hcp, hc]
          simp [hc, hpj]
        · simp [hc]
    have hcount : cs.count c ≥ 2 := by
      have h1 : 0 < (cs.take k).count c := List.count_pos_iff.mpr hp
      have h2 : 0 < (cs.drop k).count c := by
        apply List.count_pos_iff.mpr
        rw [List.mem_iff_getElem]
        exact ⟨0, by simp; omega, by simp [hckk]⟩
      have := List.count_append (a := c) (l₁ := cs.take k) (l₂ := cs.drop k)
      rw [List.take_append_drop] at this
      omega
    refine ⟨hcount, ?_⟩
    show List.Pairwise (· ≠ ·) (cs.take (cs.zipIdx.findIdx (fun (x, i) => x = c && i ≠ cs.idxOf c)))
    rw [hidx]; exact hnd


macro "refine_auto" : tactic => `(tactic| (first | (apply idxOf_le_of_getElem_c; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply nodup_of_no_rep; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply rep27; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply idxOf_le_of_getElem_c; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply nodup_of_no_rep; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply rep27; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply idxOf_le_of_getElem_c <;> simp_all; done) | (apply nodup_of_no_rep <;> simp_all; done) | (apply rep27 <;> simp_all; done) | (grind [idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27] <;> grind [idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, idxOf_le_of_getElem_c, nodup_of_no_rep, rep27]; norm_num; done) | lib_apply | ((try intros); (try unfold findFirstRepeatedChar_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide))))


set_option maxHeartbeats 1000000 in
def findFirstRepeatedChar_derived (s : String) (h_precond : findFirstRepeatedChar_precond s) : { ρ : Option Char // findFirstRepeatedChar_postcond s ρ h_precond } :=
  ⟨(match (List.range s.toList.length).find? (fun i => decide (s.toList[i]! ∈ (s.toList.take i))) with | none => none | some i => some s.toList[i]!), by refine_auto⟩

def findFirstRepeatedChar (s : String) (h_precond : findFirstRepeatedChar_precond s) : Option Char := (findFirstRepeatedChar_derived s h_precond).val

theorem findFirstRepeatedChar_spec_satisfied (s : String) (h_precond : findFirstRepeatedChar_precond s) :
    findFirstRepeatedChar_postcond s (findFirstRepeatedChar s h_precond) h_precond := (findFirstRepeatedChar_derived s h_precond).property

#print axioms findFirstRepeatedChar_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("abca") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (some ('a')))
set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("abcdef") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (none))
set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("aabbcc") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (some ('a')))
set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (none))
set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("abbc") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (some ('b')))
set_option maxHeartbeats 2000000 in
#eval (((findFirstRepeatedChar ("Aa") (by first | native_decide | trivial | (norm_num [findFirstRepeatedChar_precond]; done) | (simp [findFirstRepeatedChar_precond]; done) | decide | omega | (unfold findFirstRepeatedChar_precond; pre_wit_search)))) == (none))

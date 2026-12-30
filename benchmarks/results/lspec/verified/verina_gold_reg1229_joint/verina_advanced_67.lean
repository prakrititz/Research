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
def runLengthEncode_precond (s : String) : Prop :=
  True

def decodeRLE (lst : List (Char × Nat)) : String :=
  match lst with
  | [] => ""
  | (ch, cnt) :: tail =>
    let repeated := String.mk (List.replicate cnt ch)
    repeated ++ decodeRLE tail

@[reducible, simp]
def runLengthEncode_postcond (s : String) (result: List (Char × Nat)) (h_precond : runLengthEncode_precond (s)) : Prop :=
  (∀ pair ∈ result, pair.snd > 0) ∧
  (∀ i : Nat, i < result.length - 1 → (result[i]!).fst ≠ (result[i+1]!).fst) ∧
  decodeRLE result = s

set_option maxHeartbeats 400000 in
theorem auto_0_obl1_3_s7 : ∀ (s : String) (i : Nat) (acc : List (Char × Nat)) (h_precond : runLengthEncode_precond s) (h1i : ((i ≤ s.toList.length) ∧ (((decodeRLE acc.reverse) = (String.mk (s.toList.take i))) ∧ ((∀ p ∈ acc, 0 < p.2) ∧ (List.IsChain (fun a b => a.1 ≠ b.1) acc))))) (h1g : ¬ (i < s.toList.length)), runLengthEncode_postcond s (acc.reverse) h_precond := by
  intro s i acc h_precond h1i h1g
  unfold runLengthEncode_postcond
  obtain ⟨hi, hdec, hpos, hchain⟩ := h1i
  have hlen : i = s.toList.length := by omega
  rw [hlen, List.take_of_length_le (le_refl _)] at hdec
  refine ⟨fun p hp => hpos p (List.mem_reverse.mp hp), ?_, ?_⟩
  · have hc : List.IsChain (fun a b : Char × Nat => a.1 ≠ b.1) acc.reverse := by
      rw [List.isChain_reverse]; exact hchain.imp (fun a b h => Ne.symm h)
    intro k hk
    rw [List.isChain_iff_getElem] at hc
    have := hc k (by omega)
    rw [getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) (by omega)]; exact this
  · rw [hdec]; first | rfl | (apply String.ext; simp [Refine.string_toList_mk])

set_option maxHeartbeats 400000 in
theorem auto_1_obl2_0_s7 : ∀ (s : String) (i : Nat) (acc : List (Char × Nat)) (h_precond : runLengthEncode_precond s) (h1i : ((i ≤ s.toList.length) ∧ (((decodeRLE acc.reverse) = (String.mk (s.toList.take i))) ∧ ((∀ p ∈ acc, 0 < p.2) ∧ (List.IsChain (fun a b => a.1 ≠ b.1) acc))))) (h1g : (i < s.toList.length)), (fun (i : Nat) (acc : List (Char × Nat)) => (i ≤ s.toList.length) ∧ (((decodeRLE acc.reverse) = (String.mk (s.toList.take i))) ∧ ((∀ p ∈ acc, 0 < p.2) ∧ (List.IsChain (fun a b => a.1 ≠ b.1) acc)))) (((i + 1, if (acc.head?.map Prod.fst) = (some s.toList[i]!) then (s.toList[i]!, (acc.headD (s.toList[i]!, 0)).2 + 1) :: acc.tail else (s.toList[i]!, 1) :: acc))).1 (((i + 1, if (acc.head?.map Prod.fst) = (some s.toList[i]!) then (s.toList[i]!, (acc.headD (s.toList[i]!, 0)).2 + 1) :: acc.tail else (s.toList[i]!, 1) :: acc))).2 ∧ (fun (i : Nat) (acc : List (Char × Nat)) => s.toList.length - i) (((i + 1, if (acc.head?.map Prod.fst) = (some s.toList[i]!) then (s.toList[i]!, (acc.headD (s.toList[i]!, 0)).2 + 1) :: acc.tail else (s.toList[i]!, 1) :: acc))).1 (((i + 1, if (acc.head?.map Prod.fst) = (some s.toList[i]!) then (s.toList[i]!, (acc.headD (s.toList[i]!, 0)).2 + 1) :: acc.tail else (s.toList[i]!, 1) :: acc))).2 < (s.toList.length - i) := by
  intro s i acc h_precond h1i h1g
  have str_mk_append : ∀ (a b : List Char), String.mk (a ++ b) = String.mk a ++ String.mk b := by
    intro a b
    apply String.ext
    rw [String.toList_append]
    simp only [Refine.string_toList_mk]
  have dec_append : ∀ (xs ys : List (Char × Nat)), decodeRLE (xs ++ ys) = decodeRLE xs ++ decodeRLE ys := by
    intro xs ys
    induction xs with
    | nil => simp [decodeRLE]
    | cons p t ih =>
      obtain ⟨c, n⟩ := p
      simp only [List.cons_append, decodeRLE, ih]
      rw [String.append_assoc]
  have dec_single : ∀ (c : Char) (n : Nat), decodeRLE [(c, n)] = String.mk (List.replicate n c) := by
    intro c n
    simp [decodeRLE]
  have dec_rev_cons : ∀ (c : Char) (n : Nat) (rest : List (Char × Nat)), decodeRLE ((c, n) :: rest).reverse = decodeRLE rest.reverse ++ String.mk (List.replicate n c) := by
    intro c n rest
    rw [List.reverse_cons, dec_append, dec_single]
  have rle_step2 : ∀ (cs : List Char) (i : Nat) (acc : List (Char × Nat)), i < cs.length → (i ≤ cs.length ∧ decodeRLE acc.reverse = String.mk (cs.take i) ∧ (∀ p ∈ acc, 0 < p.2) ∧ List.IsChain (fun a b => a.1 ≠ b.1) acc) → (i + 1 ≤ cs.length ∧ decodeRLE (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc).reverse = String.mk (cs.take (i + 1)) ∧ (∀ p ∈ (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc), 0 < p.2) ∧ List.IsChain (fun a b => a.1 ≠ b.1) (if (acc.head?.map Prod.fst) = some cs[i]! then (cs[i]!, (acc.headD (cs[i]!, 0)).2 + 1) :: acc.tail else (cs[i]!, 1) :: acc)) := by
    intro cs i acc hi hinv
    obtain ⟨_, hdec, hpos, hch⟩ := hinv
    have htake : String.mk (cs.take (i + 1)) = String.mk (cs.take i) ++ String.mk [cs[i]!] := by
      rw [Refine.take_succ_bang cs i hi, str_mk_append]
    refine ⟨by omega, ?_⟩
    rw [htake, ← hdec]
    generalize cs[i]! = c
    cases acc with
    | nil =>
      simp [decodeRLE]
    | cons p rest =>
      obtain ⟨c', n⟩ := p
      split_ifs with h
      · have hc : c' = c := by simpa using h
        subst hc
        simp only [List.headD_cons, List.tail_cons]
        refine ⟨?_, ?_, ?_⟩
        · rw [dec_rev_cons, dec_rev_cons, List.replicate_succ', str_mk_append, String.append_assoc]
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp
          · exact hpos q (List.mem_cons_of_mem _ hq')
        · cases rest with
          | nil => simp
          | cons r rs =>
            rw [List.isChain_cons_cons] at hch ⊢
            exact hch
      · have hc : c' ≠ c := fun e => h (by simp [e])
        refine ⟨?_, ?_, ?_⟩
        · rw [dec_rev_cons, dec_rev_cons]; simp [List.replicate]
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp
          · exact hpos q hq'
        · rw [List.isChain_cons_cons]
          exact ⟨fun e => hc e.symm, hch⟩
  (try dsimp only); exact ⟨rle_step2 _ _ _ ‹_› ‹_›, by omega⟩


macro "refine_auto" : tactic => `(tactic| (first | ((with_reducible apply auto_0_obl1_3_s7); all_goals first | done | assumption | (simp_all; done) | omega | grind) | ((with_reducible apply auto_1_obl2_0_s7); all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply auto_0_obl1_3_s7; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply auto_1_obl2_0_s7; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply auto_0_obl1_3_s7; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply auto_1_obl2_0_s7; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply auto_0_obl1_3_s7 <;> simp_all; done) | (apply auto_1_obl2_0_s7 <;> simp_all; done) | (grind [auto_0_obl1_3_s7, auto_1_obl2_0_s7]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7] <;> grind [auto_0_obl1_3_s7, auto_1_obl2_0_s7]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7]; norm_num; done) | lib_apply | ((try intros); (try unfold runLengthEncode_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7, decodeRLE]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, auto_0_obl1_3_s7, auto_1_obl2_0_s7, decodeRLE] <;> omega) | (simp only [decodeRLE] at * <;> grind)))))

def loop1 (s : String) (h_precond : runLengthEncode_precond s) (i : Nat) (acc : List (Char × Nat)) (h1i : ((i ≤ s.toList.length) ∧ (((decodeRLE acc.reverse) = (String.mk (s.toList.take i))) ∧ ((∀ p ∈ acc, 0 < p.2) ∧ (List.IsChain (fun a b => a.1 ≠ b.1) acc))))) : { ρ : List (Char × Nat) // runLengthEncode_postcond s ρ h_precond } :=
  if h1g : (i < s.toList.length) then
    match (⟨((i + 1, if (acc.head?.map Prod.fst) = (some s.toList[i]!) then (s.toList[i]!, (acc.headD (s.toList[i]!, 0)).2 + 1) :: acc.tail else (s.toList[i]!, 1) :: acc)), by refine_auto⟩ : { ρ : Nat × (List (Char × Nat)) // (fun (i : Nat) (acc : List (Char × Nat)) => (i ≤ s.toList.length) ∧ (((decodeRLE acc.reverse) = (String.mk (s.toList.take i))) ∧ ((∀ p ∈ acc, 0 < p.2) ∧ (List.IsChain (fun a b => a.1 ≠ b.1) acc)))) (ρ).1 (ρ).2 ∧ (fun (i : Nat) (acc : List (Char × Nat)) => s.toList.length - i) (ρ).1 (ρ).2 < (s.toList.length - i) }) with
    | ⟨(i', acc'), h1b⟩ => loop1 s h_precond i' acc' h1b.1
  else ⟨(acc.reverse), by first | (have hEq : i = (s.toList.length) := (by omega); subst hEq; refine_auto) | (refine_auto)⟩
termination_by s.toList.length - i
decreasing_by
  all_goals (try simp_wf)
  all_goals (first | exact h1b.2 | omega)


set_option maxHeartbeats 1000000 in
def runLengthEncode_derived (s : String) (h_precond : runLengthEncode_precond s) : { ρ : List (Char × Nat) // runLengthEncode_postcond s ρ h_precond } :=
  (loop1 s h_precond (0) ([]) (by refine_auto))

def runLengthEncode (s : String) (h_precond : runLengthEncode_precond s) : List (Char × Nat) := (runLengthEncode_derived s h_precond).val

theorem runLengthEncode_spec_satisfied (s : String) (h_precond : runLengthEncode_precond s) :
    runLengthEncode_postcond s (runLengthEncode s h_precond) h_precond := (runLengthEncode_derived s h_precond).property

#print axioms runLengthEncode_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((runLengthEncode ("") (by first | native_decide | trivial | (norm_num [runLengthEncode_precond]; done) | (simp [runLengthEncode_precond]; done) | decide | omega | (unfold runLengthEncode_precond; pre_wit_search)))) == ([]))
set_option maxHeartbeats 2000000 in
#eval (((runLengthEncode ("aaa") (by first | native_decide | trivial | (norm_num [runLengthEncode_precond]; done) | (simp [runLengthEncode_precond]; done) | decide | omega | (unfold runLengthEncode_precond; pre_wit_search)))) == ([('a', 3)]))
set_option maxHeartbeats 2000000 in
#eval (((runLengthEncode ("abbbcccaa") (by first | native_decide | trivial | (norm_num [runLengthEncode_precond]; done) | (simp [runLengthEncode_precond]; done) | decide | omega | (unfold runLengthEncode_precond; pre_wit_search)))) == ([('a', 1), ('b', 3), ('c', 3), ('a', 2)]))
set_option maxHeartbeats 2000000 in
#eval (((runLengthEncode ("xyz") (by first | native_decide | trivial | (norm_num [runLengthEncode_precond]; done) | (simp [runLengthEncode_precond]; done) | decide | omega | (unfold runLengthEncode_precond; pre_wit_search)))) == ([('x', 1), ('y', 1), ('z', 1)]))
set_option maxHeartbeats 2000000 in
#eval (((runLengthEncode ("aabbaa") (by first | native_decide | trivial | (norm_num [runLengthEncode_precond]; done) | (simp [runLengthEncode_precond]; done) | decide | omega | (unfold runLengthEncode_precond; pre_wit_search)))) == ([('a', 2), ('b', 2), ('a', 2)]))

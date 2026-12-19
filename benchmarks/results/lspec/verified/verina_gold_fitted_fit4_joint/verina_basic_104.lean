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
structure Map (K V : Type) [BEq K] [BEq V] where
  entries : List (K × V)
deriving Inhabited

instance  (K V : Type) [BEq K] [BEq V] : BEq (Map K V) where
  beq m1 m2 := List.length m1.entries = List.length m2.entries ∧ List.beq m1.entries m2.entries

def empty {K V : Type} [BEq K] [BEq V] : Map K V := ⟨[]⟩

def insert {K V : Type} [BEq K] [BEq V] (m : Map K V) (k : K) (v : V) : Map K V :=
  let entries := m.entries.filter (fun p => ¬(p.1 == k)) ++ [(k, v)]
  ⟨entries⟩

@[reducible, simp]
def update_map_precond (m1 : Map Int Int) (m2 : Map Int Int) : Prop :=
  -- Both maps must have unique keys
  List.Nodup (m1.entries.map Prod.fst) ∧ List.Nodup (m2.entries.map Prod.fst)

def find? {K V : Type} [BEq K] [BEq V] (m : Map K V) (k : K) : Option V :=
  m.entries.find? (fun p => p.1 == k) |>.map (·.2)

@[reducible, simp]
def update_map_postcond (m1 : Map Int Int) (m2 : Map Int Int) (result: Map Int Int) (h_precond : update_map_precond (m1) (m2)) : Prop :=
  List.Pairwise (fun a b => a.1 ≤ b.1) result.entries ∧
  m2.entries.all (fun x => find? result x.1 = some x.2) ∧
  m1.entries.all (fun x =>
    match find? m2 x.1 with
    | some _ => true
    | none => find? result x.1 = some x.2
  ) ∧
  result.entries.all (fun x =>
    match find? m1 x.1 with
    | some v => match find? m2 x.1 with
      | some v' => x.2 = v'
      | none => x.2 = v
    | none => find? m2 x.1 = some x.2
  )

set_option maxHeartbeats 400000 in
theorem find_key : ∀ (l : List (Int × Int)), (l.map Prod.fst).Nodup → ∀ (p : Int × Int), p ∈ l → l.find? (fun q => q.1 == p.1) = some p := by
  intro l hnd p hp
  induction l with
  | nil => simp at hp
  | cons q t ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hq : q.1 = p.1
    · have hqp : q = p := by
        rcases List.mem_cons.mp hp with h | h
        · exact h.symm
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨p, h, hq.symm⟩)
      simp [List.find?_cons, hq, hqp]
    · have : p ∈ t := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd (by rw [h]) hq
        · exact h
      simp [List.find?_cons, hq, ih hnd.2 this]

set_option maxHeartbeats 400000 in
theorem upd104 : ∀ (m1 m2 : Map Int Int) (h : update_map_precond m1 m2), update_map_postcond m1 m2 (Map.mk (((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).mergeSort (fun a b => decide (a.1 ≤ b.1)))) h := by
  intro m1 m2 h
  obtain ⟨hn1, hn2⟩ := h
  have hperm := List.mergeSort_perm ((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries)
    (fun a b => decide (a.1 ≤ b.1))
  generalize hS : ((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).mergeSort
      (fun a b => decide (a.1 ≤ b.1)) = S at hperm
  have hkeys : ((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).map Prod.fst |>.Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, hn2, ?_⟩
    · exact (hn1.sublist (List.Sublist.map _ (List.filter_sublist)))
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := (List.mem_filter.mp hp).2
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hb
      have : (m2.entries.any (fun q' => q'.1 == p.1)) = true :=
        List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
      simp_all
  have hSkeys : (S.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr hkeys
  have hsorted : List.Pairwise (fun a b => decide (a.1 ≤ b.1) = true) S := by
    rw [← hS]
    exact List.pairwise_mergeSort (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) _
  have hfind : ∀ x, x ∈ S → find? (⟨S⟩ : Map Int Int) x.1 = some x.2 := by
    intro x hx
    show (S.find? (fun p => p.1 == x.1)).map (·.2) = some x.2
    rw [find_key S hSkeys x hx]; rfl
  unfold update_map_postcond
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsorted.imp (fun h => by simpa using h)
  · rw [List.all_eq_true]; intro x hx
    have hxS : x ∈ S := hperm.mem_iff.mpr (List.mem_append.mpr (Or.inr hx))
    exact decide_eq_true (hfind x hxS)
  · rw [List.all_eq_true]; intro x hx
    show (match (m2.entries.find? (fun p => p.1 == x.1)).map (·.2) with
      | some _ => true
      | none => decide (find? (⟨S⟩ : Map Int Int) x.1 = some x.2)) = true
    cases hf : m2.entries.find? (fun p => p.1 == x.1) with
    | some y => simp
    | none =>
      have hnone : (m2.entries.any (fun q => q.1 == x.1)) = false :=
        List.any_eq_false.mpr (fun q hq => by simpa using List.find?_eq_none.mp hf q hq)
      have hxS : x ∈ S := hperm.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hx, by simp [hnone]⟩)))
      simpa using decide_eq_true (hfind x hxS)
  · rw [List.all_eq_true]; intro y hy
    have hyU := hperm.mem_iff.mp hy
    show (match (m1.entries.find? (fun p => p.1 == y.1)).map (·.2) with
      | some v => (match (m2.entries.find? (fun p => p.1 == y.1)).map (·.2) with
        | some v' => decide (y.2 = v')
        | none => decide (y.2 = v))
      | none => decide ((m2.entries.find? (fun p => p.1 == y.1)).map (·.2) = some y.2)) = true
    rcases List.mem_append.mp hyU with hf | hm2
    · obtain ⟨hy1, hnoany⟩ := List.mem_filter.mp hf
      have h1 : m1.entries.find? (fun p => p.1 == y.1) = some y := find_key m1.entries hn1 y hy1
      have hany : (m2.entries.any (fun q => q.1 == y.1)) = false := by simpa using hnoany
      have h2 : m2.entries.find? (fun p => p.1 == y.1) = none :=
        List.find?_eq_none.mpr (fun q hq hqy => by
          have := List.any_eq_false.mp hany q hq
          exact this hqy)
      rw [h1, h2]; simp
    · have h2 : m2.entries.find? (fun p => p.1 == y.1) = some y := find_key m2.entries hn2 y hm2
      rw [h2]
      cases h1 : m1.entries.find? (fun p => p.1 == y.1) <;> simp


macro "refine_auto" : tactic => `(tactic| (first | (apply find_key; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (apply upd104; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (refine And.intro ?_ ?_ <;> first | (apply find_key; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | (refine And.intro ?_ ?_ <;> first | (apply upd104; all_goals first | done | assumption | (simp_all; done) | omega | grind) | (dsimp only; omega) | omega) | ((try dsimp only at *); (repeat' apply And.intro); all_goals (first | omega | grind | (simp_all; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104]; omega) | (simp_all; omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104, Nat.mul_comm]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104, mul_assoc]; done) | (split <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104]; done) | (split_ifs <;> simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104] <;> omega) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104, Nat.mul_comm, Nat.mul_left_comm]; done) | (rw [Refine.forall_mem_iff_idx]; grind) | (rw [Refine.exists_mem_iff_idx]; grind) | (apply find_key <;> simp_all; done) | (apply upd104 <;> simp_all; done) | (grind [find_key, upd104]) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104] <;> grind [find_key, upd104]) | (norm_num; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104]; norm_num; done) | lib_apply | ((try intros); (try unfold update_map_precond at *); (try casesm* _ ∧ _); (repeat' apply And.intro) <;> (try intros) <;> first | omega | lib_chain) | ((try intros); (try simp_all only [Refine.getElem_bang_map_range, Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.mergeSort_length', Refine.mem_dedup_mergeSort, Refine.toList_getElem_bang, Refine.append_mk_eq, Refine.string_toList_mk, Refine.string_length_mk, List.length_map, List.length_range, Refine.foldl_int_add, Refine.asString_toList', Refine.asString_length', Refine.toDigits2_all01, Refine.foldl_toDigits2, Refine.toDigits2_head, Refine.toDigits_length_pos, Refine.gather_scatter2, Refine.gather_scatter3]); (repeat' apply And.intro) <;> (try intros) <;> lib_chain) | ((try intros); (try split_ifs) <;> (try simp only [Refine.getElem_bang_append, Refine.getElem_bang_cons, Refine.getElem_bang_nil] at *) <;> (try split_ifs) <;> grind) | ((try intros); (try casesm* _ ∧ _); (try simp only [Refine.take_succ_getElem?, List.filterMap_append, List.map_append, List.filter_append, List.flatMap_append] at *); (try subst_vars); (try split) <;> (simp_all; done)) | nlinarith | (aesop; done) | decide | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104, insert, find]; done) | (simp_all [Refine.forall_mem_iff_idx, Refine.exists_mem_iff_idx, Refine.getElem_bang_mem, Refine.getElem_bang_mem_take, Refine.head_mem_take_one, Refine.string_length_mk, Refine.string_toList_mk, Refine.filter_take_succ_bang, Refine.sorted_filter_range, Refine.take_succ_bang, Refine.sum_take_succ_bang, Refine.head_bang_eq, Refine.getElem_bang_append_lt, Refine.getElem_bang_append_length, Refine.exists_le_succ, Refine.forall_le_succ, Refine.take_string_length, Refine.forall_mem_toList_iff_idx, Refine.exists_mem_toList_iff_idx, Refine.forall_mem_array_iff_idx, Refine.exists_mem_array_iff_idx, Refine.getElem_bang_map_range, Refine.mem_dedup_mergeSort, Refine.mergeSort_isPerm, Refine.isPerm_mergeSort, Refine.mem_mergeSort', Refine.length_filter_range_succ, Refine.filter_mergeSort_key_int, Refine.filter_mergeSort_key_nat, Refine.gather_scatter2, Refine.gather_scatter3, Refine.map_toList_mk, Refine.map_comp_toList_mk, Refine.foldl_int_add, Refine.arr_foldl_push_filter, Refine.arr_all_foldl_push_filter, Refine.idxOf_filter_ne_append, Refine.filter_ne_append_filter_eq_perm, Refine.reverse_isPerm, Refine.asString_toList', Refine.asString_length', Refine.append_mk_toList, Refine.append_mk_length, Refine.append_mk_eq, String.length_toList, List.range_succ, -List.take_append_getElem, -List.getElem!_eq_getElem?_getD, find_key, upd104, insert, find] <;> omega) | (simp only [insert, find] at * <;> grind)))))


set_option maxHeartbeats 1000000 in
def update_map_derived (m1 : Map Int Int) (m2 : Map Int Int) (h_precond : update_map_precond m1 m2) : { ρ : Map Int Int // update_map_postcond m1 m2 ρ h_precond } :=
  ⟨(Map.mk (((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).mergeSort (fun a b => decide (a.1 ≤ b.1)))), by refine_auto⟩

def update_map (m1 : Map Int Int) (m2 : Map Int Int) (h_precond : update_map_precond m1 m2) : Map Int Int := (update_map_derived m1 m2 h_precond).val

theorem update_map_spec_satisfied (m1 : Map Int Int) (m2 : Map Int Int) (h_precond : update_map_precond m1 m2) :
    update_map_postcond m1 m2 (update_map m1 m2 h_precond) h_precond := (update_map_derived m1 m2 h_precond).property

#print axioms update_map_spec_satisfied

set_option maxHeartbeats 2000000 in
#eval (((update_map (⟨[(1, 10), (2, 20)]⟩) (⟨[(2, 30), (3, 40)]⟩) (by first | native_decide | trivial | (norm_num [update_map_precond]; done) | (simp [update_map_precond]; done) | decide | omega | (unfold update_map_precond; pre_wit_search)))) == (⟨[(1, 10), (2, 30), (3, 40)]⟩))
set_option maxHeartbeats 2000000 in
#eval (((update_map (⟨[(1, 100)]⟩) (⟨[(1, 200)]⟩) (by first | native_decide | trivial | (norm_num [update_map_precond]; done) | (simp [update_map_precond]; done) | decide | omega | (unfold update_map_precond; pre_wit_search)))) == (⟨[(1, 200)]⟩))
set_option maxHeartbeats 2000000 in
#eval (((update_map (⟨[(5, 50), (6, 60)]⟩) (⟨[]⟩) (by first | native_decide | trivial | (norm_num [update_map_precond]; done) | (simp [update_map_precond]; done) | decide | omega | (unfold update_map_precond; pre_wit_search)))) == (⟨[(5, 50), (6, 60)]⟩))
set_option maxHeartbeats 2000000 in
#eval (((update_map (⟨[]⟩) (⟨[(7, 70)]⟩) (by first | native_decide | trivial | (norm_num [update_map_precond]; done) | (simp [update_map_precond]; done) | decide | omega | (unfold update_map_precond; pre_wit_search)))) == (⟨[(7, 70)]⟩))
set_option maxHeartbeats 2000000 in
#eval (((update_map (⟨[(1, 1), (2, 2), (3, 3)]⟩) (⟨[(2, 20), (4, 40)]⟩) (by first | native_decide | trivial | (norm_num [update_map_precond]; done) | (simp [update_map_precond]; done) | decide | omega | (unfold update_map_precond; pre_wit_search)))) == (⟨[(1, 1), (2, 20), (3, 3), (4, 40)]⟩))

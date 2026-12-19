
/-- second occurrence of `v` (`idxOf` plus the next `idxOf` after it): if `v` occurs twice, there are indices
`f < j` holding it, `j` is that second occurrence, and `f` is the first -/
theorem second_occ_spec {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (v : α) (hc : 1 < l.count v) :
    l.idxOf v < l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v ∧
    l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v < l.length ∧
    l[l.idxOf v]! = v ∧ l[l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v]! = v ∧
    (∀ k, k < l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v → k ≠ l.idxOf v → k < l.length → l[k]! ≠ v) := by
  have hmem : v ∈ l := List.count_pos_iff.mp (by omega)
  have hf : l.idxOf v < l.length := List.idxOf_lt_length_of_mem hmem
  have hgf : l[l.idxOf v] = v := List.getElem_idxOf hf
  have hnot : ∀ k (hk : k < l.idxOf v), l[k]'(by omega) ≠ v := by
    intro k hk h
    have := List.not_of_lt_findIdx (p := (· == v)) (xs := l) (i := k) hk
    simp [h] at this
  have htake : (l.take (l.idxOf v)).count v = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_take] at hk
    rw [List.getElem_take] at hke
    exact hnot k (by omega) hke
  have hsplit := List.take_append_drop (l.idxOf v + 1) l
  have hcnt : l.count v = (l.take (l.idxOf v + 1)).count v + (l.drop (l.idxOf v + 1)).count v := by
    conv_lhs => rw [← hsplit]
    exact List.count_append ..
  rw [List.take_succ_eq_append_getElem hf, List.count_append, htake, hgf, List.count_singleton_self] at hcnt
  have hdm : v ∈ l.drop (l.idxOf v + 1) := List.count_pos_iff.mp (by omega)
  have hd : (l.drop (l.idxOf v + 1)).idxOf v < (l.drop (l.idxOf v + 1)).length := List.idxOf_lt_length_of_mem hdm
  have hgd : (l.drop (l.idxOf v + 1))[(l.drop (l.idxOf v + 1)).idxOf v] = v := List.getElem_idxOf hd
  rw [List.getElem_drop] at hgd
  simp only [List.length_drop] at hd
  have hnotd : ∀ k (hk : k < (l.drop (l.idxOf v + 1)).idxOf v), l[l.idxOf v + 1 + k]'(by omega) ≠ v := by
    intro k hk h
    have := List.not_of_lt_findIdx (p := (· == v)) (xs := l.drop (l.idxOf v + 1)) (i := k) hk
    simp [h] at this
  refine ⟨by omega, by omega, by rw [getElem!_pos l _ hf, hgf], by rw [getElem!_pos l _ (by omega), hgd], ?_⟩
  intro k hk hne hkl h
  rw [getElem!_pos l k hkl] at h
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact hnot k h1 h
  · obtain ⟨d, rfl⟩ : ∃ d, k = l.idxOf v + 1 + d := ⟨k - (l.idxOf v + 1), by omega⟩
    exact hnotd d (by omega) h

/-- first duplicate: if `l.take i` has no repeats and `l[i]` occurs in it, `l[i]` occurs at least twice, its second
occurrence is `i`, and every value occurring at least twice has its second occurrence at `i` or later (Verina
advanced_12, `secondOccIdx`) -/
theorem first_dup_facts {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (s : α → Nat) (hs : ∀ v, s v = l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v) :
    1 < l.count l[i]! ∧ s l[i]! = i ∧ ∀ y, 1 < l.count y → i ≤ s y := by
  have huniq : ∀ a b, a < i → b < i → l[a]! = l[b]! → a = b := by
    intro a b ha hb hab
    rw [getElem!_pos l a (by omega), getElem!_pos l b (by omega)] at hab
    by_contra hne
    rw [List.pairwise_iff_getElem] at hnd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnd a b (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab)
    · exact hnd b a (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab.symm)
  have hc : 1 < l.count l[i]! := by
    have hsub := (List.take_sublist (i + 1) l).count_le l[i]!
    rw [List.take_succ_eq_append_getElem hi, ← getElem!_pos l i hi, List.count_append,
      List.count_singleton_self] at hsub
    have hpos := List.count_pos_iff.mpr hmem
    omega
  have hge : ∀ y, 1 < l.count y → i ≤ s y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, -⟩ := second_occ_spec l y hy
    rw [hs]
    by_contra hlt
    push_neg at hlt
    have := huniq (l.idxOf y) _ (by omega) hlt (by rw [h3, h4])
    omega
  refine ⟨hc, ?_, hge⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := second_occ_spec l l[i]! hc
  have hle := hge _ hc
  rw [hs] at hle ⊢
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take] at hj0
  replace hj0 : j0 < i := by omega
  rw [List.getElem_take] at hj0e
  have hfle : l.idxOf l[i]! ≤ j0 := by
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[i]!)) (xs := l) (i := j0) h
    simp [hj0e] at this
  by_contra hne
  exact h5 i (by omega) (by omega) hi rfl

/-- the `all` form of a first-duplicate postcondition -/
theorem first_dup_all {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (s : α → Nat) (hs : ∀ v, s v = l.idxOf v + 1 + (l.drop (l.idxOf v + 1)).idxOf v) :
    l.count l[i]! > 1 ∧ l.all (fun y => decide (l.count y = 1 ∨ s l[i]! ≤ s y)) = true := by
  obtain ⟨h1, h2, h3⟩ := first_dup_facts l i hi hnd hmem s hs
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true]
  intro y hy
  have hp := List.count_pos_iff.mpr hy
  simp only [decide_eq_true_eq]
  by_cases h : l.count y = 1
  · exact Or.inl h
  · exact Or.inr (by rw [h2]; exact h3 y (by omega))



theorem probe_r0 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 < (lst.length - i) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    have _fs := first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := _fs
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r1 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, seen ++ [lst[i]!], some lst[i]!))).1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, seen ++ [lst[i]!], some lst[i]!))).1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.1 (((i + 1, seen ++ [lst[i]!], some lst[i]!))).2.2 < (lst.length - i) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    have _fs := first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := _fs
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r3 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (lst[i]!) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    have _fs := first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := _fs
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


theorem probe_r6 (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (k : Nat) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) (h8 : ((k < i) ∧ (lst[k]! = d))) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (d) := by
  (try beta_reduce)
  (try casesm* _ ∧ _)
  (try subst_vars)
  have _hlt : i < lst.length := by omega
  have _hnd : List.Pairwise (fun a b => a ≠ b) (lst.take i) := by
    first | assumption | (simp only [forall_const, true_implies, eq_self_iff_true] at *; assumption) | simp_all
  by_cases _hm : lst[i]! ∈ lst.take i
  · have _fd := first_dup_all lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    have _fs := first_dup_facts lst i _hlt _hnd _hm (secondOccIdx lst) (fun v => rfl)
    obtain ⟨_fc, _fe, _fg⟩ := _fs
    first
    | exact ⟨_fd.1, by omega, _fd.2⟩
    | (simp only [_hm, ite_true, if_pos]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], by simp, fun x hx => ?_⟩, by omega⟩
       cases hx
       exact ⟨_fd.1, by omega, _fd.2⟩)
  · first
    | exact absurd (by assumption) _hm
    | (simp only [_hm, ite_false, if_neg, if_false]
       refine ⟨⟨by omega, by first | rfl | exact (Refine.take_succ_bang lst i _hlt).symm | simp [Refine.take_succ_bang lst i _hlt], fun _ => ?_, fun x hx => by cases hx⟩, by omega⟩
       (try rw [Refine.take_succ_bang lst i _hlt])
       exact List.nodup_append.mpr ⟨_hnd, List.nodup_singleton _, fun a ha b hb => by
         simp only [List.mem_singleton] at hb; subst hb; intro h; exact _hm (h ▸ ha)⟩)


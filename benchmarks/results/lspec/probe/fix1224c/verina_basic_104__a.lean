theorem filter_append_alist_spec {K V : Type} [DecidableEq K] (l1 l2 : List (K × V)) (h1 : (l1.map Prod.fst).Nodup)
    (h2 : (l2.map Prod.fst).Nodup) :
    ((l1.filter (fun p => !(l2.any (fun q => q.1 == p.1))) ++ l2).map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ l1.filter (fun p => !(l2.any (fun q => q.1 == p.1))) ++ l2 ↔ (k, v) ∈ l2 ∨ ((k, v) ∈ l1 ∧ ∀ w, (k, w) ∉ l2) := by
  refine ⟨?_, fun k v => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h1.sublist (List.Sublist.map _ List.filter_sublist), h2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hn := (List.mem_filter.mp hp).2
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hb
    have : (l2.any (fun q' => q'.1 == p.1)) = true := List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩
    simp_all
  · simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    constructor
    · rintro (⟨hm, hn⟩ | hm)
      · exact Or.inr ⟨hm, fun w hw => hn _ hw rfl⟩
      · exact Or.inl hm
    · rintro (hm | ⟨hm, hn⟩)
      · exact Or.inr hm
      · refine Or.inl ⟨hm, fun q hq he => ?_⟩
        obtain ⟨a, b⟩ := q
        simp only at he
        subst he
        exact hn b hq
theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (h_precond : update_map_precond m1 m2) :
    update_map_postcond m1 m2 (Map.mk (((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).mergeSort (fun a b => decide (a.1 ≤ b.1)))) h_precond := by
  (try unfold update_map_precond at h_precond)
  obtain ⟨hn1, hn2⟩ := h_precond
  obtain ⟨hU, hmem⟩ := filter_append_alist_spec m1.entries m2.entries hn1 hn2
  generalize m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1))) ++ m2.entries = UL at hU hmem ⊢
  have hperm : (UL.mergeSort (fun a b => decide (a.1 ≤ b.1))).Perm UL := List.mergeSort_perm _ _
  have hR : ((UL.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup := (hperm.map _).nodup_iff.mpr hU
  have F1 : ∀ k v, find? m1 k = some v ↔ (k, v) ∈ m1.entries := Refine.alist_find_some m1.entries hn1
  have F2 : ∀ k v, find? m2 k = some v ↔ (k, v) ∈ m2.entries := Refine.alist_find_some m2.entries hn2
  have FR : ∀ k v, find? (Map.mk (UL.mergeSort (fun a b => decide (a.1 ≤ b.1)))) k = some v ↔ (k, v) ∈ UL :=
    fun k v => (Refine.alist_find_some _ hR k v).trans hperm.mem_iff
  have N1 : ∀ k, find? m1 k = none ↔ ∀ v, (k, v) ∉ m1.entries := Refine.alist_find_none m1.entries
  have N2 : ∀ k, find? m2 k = none ↔ ∀ v, (k, v) ∉ m2.entries := Refine.alist_find_none m2.entries
  have hsorted : List.Pairwise (fun a b => a.1 ≤ b.1) (UL.mergeSort (fun a b => decide (a.1 ≤ b.1))) :=
    (List.pairwise_mergeSort (le := fun a b : Int × Int => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) UL).imp (fun h => by simpa using h)
  generalize UL.mergeSort (fun a b => decide (a.1 ≤ b.1)) = R at hperm hR FR hsorted ⊢
  unfold update_map_postcond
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
      · exact absurd hx' ((N1 k).mp h1 v)

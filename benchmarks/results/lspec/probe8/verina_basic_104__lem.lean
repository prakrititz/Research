/-- association list with unique keys: looking up `k` gives `some v` exactly when `(k, v)` is an entry -/
theorem alist_find_some {K V : Type} [DecidableEq K] (l : List (K × V)) (hnd : (l.map Prod.fst).Nodup) (k : K) (v : V) :
    (l.find? (fun p => p.1 == k)).map (·.2) = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha, ht⟩ := hnd
    by_cases h : a1 = k
    · subst h
      have hk : ∀ w, (a1, w) ∉ t := fun w hw => ha (List.mem_map.mpr ⟨_, hw, rfl⟩)
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro e; exact Or.inl e.symm
      · rintro (e | e)
        · exact e.symm
        · exact absurd e (hk v)
    · have hb : (a1 == k) = false := by simpa using h
      simp only [List.find?_cons, hb, List.mem_cons, Prod.mk.injEq]
      rw [ih ht]
      constructor
      · exact Or.inr
      · rintro (⟨e, -⟩ | e)
        · exact absurd e.symm h
        · exact e

/-- looking up `k` gives `none` exactly when no entry has key `k` -/
theorem alist_find_none {K V : Type} [DecidableEq K] (l : List (K × V)) (k : K) :
    (l.find? (fun p => p.1 == k)).map (·.2) = none ↔ ∀ v, (k, v) ∉ l := by
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h v hv; exact absurd (by simp) (h _ hv)
  · intro h x hx; obtain ⟨x1, x2⟩ := x; simp only [beq_iff_eq]; rintro rfl; exact h x2 hx

/-- folding "replace or add" (`ins m k v` = the entries without key `k`, then `(k, v)`) over a list with unique keys:
keys stay unique, and an entry is in the result iff it is in the list, or it was in `m` and its key is not in the list -/
theorem fold_insert_spec {K V M : Type} [DecidableEq K] (E : M → List (K × V)) (ins : M → K → V → M)
    (hins : ∀ m k v, E (ins m k v) = (E m).filter (fun p => ¬(p.1 == k)) ++ [(k, v)])
    (L : List (K × V)) (hL : (L.map Prod.fst).Nodup) (m : M) (hm : ((E m).map Prod.fst).Nodup) :
    ((E (L.foldl (fun acc p => ins acc p.1 p.2) m)).map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ E (L.foldl (fun acc p => ins acc p.1 p.2) m) ↔ (k, v) ∈ L ∨ ((k, v) ∈ E m ∧ ∀ w, (k, w) ∉ L) := by
  induction L generalizing m with
  | nil => simp [hm]
  | cons p L ih =>
    obtain ⟨p1, p2⟩ := p
    rw [List.map_cons, List.nodup_cons] at hL
    obtain ⟨hp, hL⟩ := hL
    have hpL : ∀ w, (p1, w) ∉ L := fun w hw => hp (List.mem_map.mpr ⟨_, hw, rfl⟩)
    have hm' : ((E (ins m p1 p2)).map Prod.fst).Nodup := by
      rw [hins, List.map_append, List.nodup_append]
      refine ⟨(hm.sublist ((List.filter_sublist).map _)), by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_map, List.mem_filter] at ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := ha
      subst hb
      simpa using hx
    obtain ⟨ih1, ih2⟩ := ih hL (ins m p1 p2) hm'
    simp only [List.foldl_cons]
    refine ⟨ih1, fun k v => ?_⟩
    rw [ih2, hins, List.mem_append, List.mem_filter, List.mem_singleton]
    simp only [Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | ⟨(⟨h1, h2⟩ | ⟨rfl, rfl⟩), h3⟩)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · refine Or.inr ⟨h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with e | hw
        · exact h2 (Prod.mk.inj e).1
        · exact h3 w hw
      · exact Or.inl List.mem_cons_self
    · rintro (h | ⟨h1, h2⟩)
      · rcases List.mem_cons.mp h with e | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpL⟩
        · exact Or.inl h
      · exact Or.inr ⟨Or.inl ⟨h1, fun e => h2 p2 (by rw [e]; exact List.mem_cons_self)⟩,
          fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩

theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (u : Map Int Int) (h_precond : update_map_precond m1 m2) (h1 : (u = (m2.entries.foldl (fun acc p => insert acc p.1 p.2) m1))) :
    update_map_postcond m1 m2 (Map.mk (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)))) h_precond := by
  obtain ⟨hn1, hn2⟩ := h_precond
  obtain ⟨hU, hmem⟩ := fold_insert_spec Map.entries insert (fun m k v => rfl) m2.entries hn2 m1 hn1
  rw [← h1] at hU hmem
  have hperm : (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))).Perm u.entries := List.mergeSort_perm _ _
  have hR : ((u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup := (hperm.map _).nodup_iff.mpr hU
  have F1 : ∀ k v, find? m1 k = some v ↔ (k, v) ∈ m1.entries := alist_find_some m1.entries hn1
  have F2 : ∀ k v, find? m2 k = some v ↔ (k, v) ∈ m2.entries := alist_find_some m2.entries hn2
  have FR : ∀ k v, find? (Map.mk (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)))) k = some v ↔ (k, v) ∈ u.entries :=
    fun k v => (alist_find_some _ hR k v).trans hperm.mem_iff
  have N1 : ∀ k, find? m1 k = none ↔ ∀ v, (k, v) ∉ m1.entries := alist_find_none m1.entries
  have N2 : ∀ k, find? m2 k = none ↔ ∀ v, (k, v) ∉ m2.entries := alist_find_none m2.entries
  have hsorted : List.Pairwise (fun a b => a.1 ≤ b.1) (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))) :=
    (List.pairwise_mergeSort (le := fun a b : Int × Int => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) u.entries).imp (fun h => by simpa using h)
  generalize u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)) = R at hperm hR FR hsorted ⊢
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

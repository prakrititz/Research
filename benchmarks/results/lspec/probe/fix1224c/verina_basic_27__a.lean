theorem idxOf_le_of_getElem? {α : Type} [DecidableEq α] (s : List α) (k : Nat) (a : α) (h : s[k]? = some a) :
    s.idxOf a ≤ k := by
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
theorem pairwise_ne_take_of_no_rep {α : Type} [DecidableEq α] [Inhabited α] (cs : List α) (n : Nat) (hn : n ≤ cs.length)
    (h : ∀ i, i < n → cs[i]! ∉ cs.take i) : List.Pairwise (· ≠ ·) (cs.take n) := by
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
theorem first_rep_none {α : Type} [DecidableEq α] [Inhabited α] (cs : List α)
    (hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) = none) : List.Pairwise (· ≠ ·) cs := by
  have hnone := List.find?_eq_none.mp hf
  have := pairwise_ne_take_of_no_rep cs cs.length (le_refl _) (fun i hi => by
    have := hnone i (List.mem_range.mpr hi)
    simpa using this)
  simpa using this
theorem first_rep_some {α : Type} [DecidableEq α] [Inhabited α] (cs : List α) (k : Nat)
    (hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) = some k) :
    cs.count cs[k]! ≥ 2 ∧
      List.Pairwise (· ≠ ·) (cs.take (cs.zipIdx.findIdx (fun (x, i) => x = cs[k]! && i ≠ cs.idxOf cs[k]!))) := by
  obtain ⟨hp0, k', hk, hki, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
  simp only [List.getElem_range] at hki hbefore
  subst hki
  have hi : k' < cs.length := by simpa using hk
  have hp : cs[k']! ∈ cs.take k' := by simpa using hp0
  have hmin : ∀ j, j < k' → cs[j]! ∉ cs.take j := by
    intro j hj hmem
    have := hbefore j (by omega)
    have h' : decide (cs[j]! ∈ cs.take j) = true := decide_eq_true hmem
    rw [h'] at this
    simp at this
  have hnd := pairwise_ne_take_of_no_rep cs k' (by omega) hmin
  generalize hc : cs[k']! = c at hp ⊢
  have hckk : cs[k'] = c := by rw [← hc, getElem!_pos cs k' hi]
  have hp1 : cs.idxOf c < k' := by
    obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hp
    have hj' : j < k' := by simp at hj; omega
    have hjs : j < cs.length := by omega
    have h1 : cs[j]? = some c := by
      rw [List.getElem?_eq_getElem hjs]; simp at hjc; simp [hjc]
    have := idxOf_le_of_getElem? cs j c h1
    omega
  have hidx : cs.zipIdx.findIdx (fun (x, i) => x = c && i ≠ cs.idxOf c) = k' := by
    rw [List.findIdx_eq (by simpa using hi)]
    constructor
    · simp only [List.getElem_zipIdx, hckk]
      simp; omega
    · intro j hj
      simp only [List.getElem_zipIdx]
      have hjl : j < cs.length := by omega
      by_cases hcj' : cs[j] = c
      · have hcj : cs[j]? = some c := by rw [List.getElem?_eq_getElem hjl, hcj']
        have hpj : j = cs.idxOf c := by
          rcases lt_trichotomy j (cs.idxOf c) with h | h | h
          · have hle := idxOf_le_of_getElem? cs j c hcj
            omega
          · exact h
          · exfalso
            have hpl : cs.idxOf c < cs.length := by omega
            have hcp : cs[cs.idxOf c]'hpl = c := List.getElem_idxOf hpl
            have := List.pairwise_iff_getElem.mp hnd (cs.idxOf c) j (by simp; omega) (by simp; omega) h
            simp only [List.getElem_take] at this
            apply this
            rw [hcp, hcj']
        simp [hcj', hpj]
      · simp [hcj']
  have hcount : cs.count c ≥ 2 := by
    have h1 : 0 < (cs.take k').count c := List.count_pos_iff.mpr hp
    have h2 : 0 < (cs.drop k').count c := by
      apply List.count_pos_iff.mpr
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp [hckk]⟩
    have := List.count_append (a := c) (l₁ := cs.take k') (l₂ := cs.drop k')
    rw [List.take_append_drop] at this
    omega
  refine ⟨hcount, ?_⟩
  rw [hidx]; exact hnd
theorem probe (s : String) (h_precond : findFirstRepeatedChar_precond s) :
    findFirstRepeatedChar_postcond s (match (List.range s.toList.length).find? (fun i => decide (s.toList[i]! ∈ (s.toList.take i))) with | none => none | some i => some s.toList[i]!) h_precond := by
  unfold findFirstRepeatedChar_postcond
  dsimp only
  generalize s.toList = cs
  cases hf : (List.range cs.length).find? (fun i => decide (cs[i]! ∈ cs.take i)) with
  | none => exact first_rep_none cs hf
  | some k => exact first_rep_some cs k hf

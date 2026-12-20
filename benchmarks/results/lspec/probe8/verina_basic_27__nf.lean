/-- the first index that is not a first occurrence (`zipIdx.findIdx (j ≠ idxOf x)`) of a list with a repeat: it is in
range, the prefix before it has no repeats, and the element there already occurs in that prefix (Verina basic_27) -/
theorem first_nonfirst_facts {α : Type} [DecidableEq α] [Inhabited α] (l : List α)
    (hnp : ¬ List.Pairwise (fun a b => a ≠ b) l)
    (q : α × Nat → Bool) (hq : ∀ x j, q (x, j) = decide (j ≠ l.idxOf x)) (i : Nat) (hi : i = l.zipIdx.findIdx q) :
    i < l.length ∧ List.Pairwise (fun a b => a ≠ b) (l.take i) ∧ l[i]! ∈ l.take i := by
  subst hi
  -- the first occurrence of a value is at or before any index holding it
  have hmin : ∀ a (ha : a < l.length), l.idxOf l[a] ≤ a := by
    intro a ha
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[a])) (xs := l) (i := a) h
    simp at this
  have hq' : ∀ j (hj : j < l.zipIdx.length), q (l.zipIdx[j]) = decide (j ≠ l.idxOf (l[j]'(by simpa using hj))) := by
    intro j hj
    rw [List.getElem_zipIdx, Nat.zero_add, hq]
  have hlt : l.zipIdx.findIdx q < l.length := by
    rw [List.pairwise_iff_getElem] at hnp
    push_neg at hnp
    obtain ⟨a, b, ha, hb, hab, he⟩ := hnp
    have hbz : b < l.zipIdx.length := by simpa using hb
    have := List.findIdx_lt_length_of_exists (p := q) (xs := l.zipIdx) ⟨l.zipIdx[b], List.getElem_mem hbz, by
      rw [hq' b hbz, decide_eq_true_eq]
      have := hmin a ha
      rw [he] at this
      omega⟩
    simpa using this
  have hltz : l.zipIdx.findIdx q < l.zipIdx.length := by simpa using hlt
  -- before the index every position is a first occurrence
  have hbefore : ∀ j (hj : j < l.zipIdx.findIdx q), l.idxOf (l[j]'(by omega)) = j := by
    intro j hj
    have := List.not_of_lt_findIdx hj
    rw [hq' j (by omega)] at this
    simp at this
    omega
  have hat : l.zipIdx.findIdx q ≠ l.idxOf l[l.zipIdx.findIdx q] := by
    have := List.findIdx_getElem (w := hltz)
    rw [hq' _ hltz] at this
    simpa using this
  refine ⟨hlt, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab he
    simp only [List.length_take] at ha hb
    simp only [List.getElem_take] at he
    have h1 := hbefore a (by omega)
    have h2 := hbefore b (by omega)
    rw [he] at h1
    omega
  · rw [getElem!_pos l _ hlt]
    have hm := hmin _ hlt
    have hk : l.idxOf l[l.zipIdx.findIdx q] < l.zipIdx.findIdx q := by omega
    have hkl : l.idxOf l[l.zipIdx.findIdx q] < l.length := by omega
    rw [List.mem_iff_getElem]
    refine ⟨l.idxOf l[l.zipIdx.findIdx q], by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take]
    exact List.getElem_idxOf hkl


theorem probe_r0 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i)))) (h1g : ¬ ((i < s.length) ∧ (s.toList[i]! ∉ (s.toList.take i)))) :
    findFirstRepeatedChar_postcond s (if i = s.length then none else some s.toList[i]!) h_precond := by
  obtain ⟨hle, hnd⟩ := h1i
  by_cases hi : i = s.length
  · rw [if_pos hi]
    unfold findFirstRepeatedChar_postcond
    dsimp only
    rw [hi] at hnd
    simpa [List.take_of_length_le, String.length] using hnd
  · rw [if_neg hi]
    have hlt : i < s.toList.length := by simp only [String.length] at *; omega
    have hm : s.toList[i]! ∈ s.toList.take i := by
      by_contra h; exact h1g ⟨by simp only [String.length] at *; omega, h⟩
    unfold findFirstRepeatedChar_postcond
    dsimp only
    rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
    refine ⟨?_, hnd⟩
    have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
    rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
    have hpos := List.count_pos_iff.mpr hm
    omega


theorem probe_r1 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[i]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega


theorem probe_r2 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega


theorem probe_r3 (s : String) (i : Nat) (j : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) (h6 : (j = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[i]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega


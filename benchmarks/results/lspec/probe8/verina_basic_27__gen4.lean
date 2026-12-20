theorem probe_r0_obl1_3 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i)))) (h1g : ¬ ((i < s.length) ∧ (s.toList[i]! ∉ (s.toList.take i)))) :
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


theorem probe_r1_obl6_0 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[i]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := Refine.first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega


theorem probe_r2_obl6_0 (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := Refine.first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega


theorem probe_r3_obl8_0 (s : String) (i : Nat) (j : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1 : ¬ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) s.toList)) (h4 : (i = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) (h6 : (j = (s.toList.zipIdx.findIdx (fun (x, j) => j ≠ (s.toList.idxOf x))))) :
    findFirstRepeatedChar_postcond s (some s.toList[i]!) h_precond := by
  obtain ⟨hlt, hnd, hm⟩ := Refine.first_nonfirst_facts s.toList h1 _ (fun x j => by simp) i h4
  (try rw [← h4])
  unfold findFirstRepeatedChar_postcond
  dsimp only
  rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr hm
  omega



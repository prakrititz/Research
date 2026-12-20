theorem probe_a (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i)))) (h1g : ¬ ((i < s.length) ∧ (s.toList[i]! ∉ (s.toList.take i)))) :
    findFirstRepeatedChar_postcond s (if i = s.length then none else some s.toList[i]!) h_precond := by
  obtain ⟨hle, hnd⟩ := h1i
  by_cases hlt : i < s.toList.length
  · have hm : s.toList[i]! ∈ s.toList.take i := by
      by_contra h; exact h1g ⟨by (try simp only [String.length] at *); omega, h⟩
    have hi : ¬ i = s.length := by (try simp only [String.length] at *); omega
    first | rw [if_neg hi] | rw [if_pos hlt]
    unfold findFirstRepeatedChar_postcond
    dsimp only
    rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
    refine ⟨?_, hnd⟩
    have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
    rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
    have hpos := List.count_pos_iff.mpr hm
    omega
  · have hi : i = s.length := by (try simp only [String.length] at *); omega
    first | rw [if_pos hi] | rw [if_neg hlt]
    rw [List.take_of_length_le (by (try simp only [String.length] at *); omega)] at hnd
    unfold findFirstRepeatedChar_postcond
    dsimp only
    exact hnd


theorem probe_b (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.toList.length) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i)))) (h1g : ¬ ((i < s.toList.length) ∧ (¬ (s.toList[i]! ∈ (s.toList.take i))))) :
    findFirstRepeatedChar_postcond s (if i < s.toList.length then some s.toList[i]! else none) h_precond := by
  obtain ⟨hle, hnd⟩ := h1i
  by_cases hlt : i < s.toList.length
  · have hm : s.toList[i]! ∈ s.toList.take i := by
      by_contra h; exact h1g ⟨by (try simp only [String.length] at *); omega, h⟩
    have hi : ¬ i = s.length := by (try simp only [String.length] at *); omega
    first | rw [if_neg hi] | rw [if_pos hlt]
    unfold findFirstRepeatedChar_postcond
    dsimp only
    rw [Refine.second_occ_findIdx s.toList i hlt hnd hm _ (fun x j => by simp [Bool.decide_and])]
    refine ⟨?_, hnd⟩
    have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
    rw [Refine.take_succ_bang s.toList i hlt, List.count_append, List.count_singleton_self] at hsub
    have hpos := List.count_pos_iff.mpr hm
    omega
  · have hi : i = s.length := by (try simp only [String.length] at *); omega
    first | rw [if_pos hi] | rw [if_neg hlt]
    rw [List.take_of_length_le (by (try simp only [String.length] at *); omega)] at hnd
    unfold findFirstRepeatedChar_postcond
    dsimp only
    exact hnd



theorem probeA (s : String) (i : Nat) (res : Option Char) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (match res with | none => List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i) | some c => let cs := s.toList; let secondIdx := cs.zipIdx.findIdx (fun (x, j) => (x = c) ∧ (j ≠ (cs.idxOf c))); ((cs.count c) ≥ 2) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (cs.take secondIdx))))) (h1g : ¬ ((res = none) ∧ (i < s.length))) :
    findFirstRepeatedChar_postcond s (res) h_precond := by
  unfold findFirstRepeatedChar_postcond
  cases res with
  | none =>
    simp only [not_and, not_lt] at h1g
    have hi := h1g rfl
    obtain ⟨_, h2⟩ := h1i
    simp only at h2 ⊢
    rwa [List.take_of_length_le (by simp only [String.length] at *; omega)] at h2
  | some c =>
    obtain ⟨_, h2⟩ := h1i
    simp only at h2 ⊢
    obtain ⟨h3, h4⟩ := h2
    refine ⟨h3, ?_⟩
    convert h4 using 4
    funext p
    simp [Bool.decide_and]

theorem probeB (s : String) (i : Nat) (res : Option Char) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (match res with | none => List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i) | some c => let cs := s.toList; let secondIdx := cs.zipIdx.findIdx (fun (x, j) => (x = c) ∧ (j ≠ (cs.idxOf c))); ((cs.count c) ≥ 2) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (cs.take secondIdx))))) (h1g : ¬ ((res = none) ∧ (i < s.length))) :
    findFirstRepeatedChar_postcond s (res) h_precond := by
  cases res <;> simp_all [List.take_of_length_le, Bool.decide_and, String.length]

theorem probeC (s : String) (i : Nat) (res : Option Char) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (match res with | none => List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i) | some c => let cs := s.toList; let secondIdx := cs.zipIdx.findIdx (fun (x, j) => (x = c) ∧ (j ≠ (cs.idxOf c))); ((cs.count c) ≥ 2) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (cs.take secondIdx))))) (h1g : ¬ ((res = none) ∧ (i < s.length))) :
    findFirstRepeatedChar_postcond s (res) h_precond := by
  cases res <;> simp_all [Bool.decide_and] <;> (first | (rw [List.take_of_length_le (by simp [String.length] at *; omega)] at h1i; exact h1i.2) | grind [List.take_of_length_le])

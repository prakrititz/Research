theorem exists_pow_iff_range (b n B : Nat) (hb : 2 ≤ b) (hB : Nat.log b n < B) :
    (∃ m, n = b ^ m) ↔ (List.range B).any (fun m => decide (b ^ m = n)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m, List.mem_range.mpr ?_, by simp⟩
    rw [Nat.log_pow (by omega)] at hB; exact hB
  · rintro ⟨m, _, hm⟩
    exact ⟨m, (of_decide_eq_true hm).symm⟩

theorem probe (n : Nat) (h_precond : ifPowerOfFour_precond n) :
    ifPowerOfFour_postcond n ((List.range (Nat.log 2 n + 1)).any (fun m => decide (4 ^ m = n))) h_precond := by
  (try unfold ifPowerOfFour_postcond ifPowerOfFour_precond at *)
  rw [exists_pow_iff_range 4 n _ (by norm_num)]
  exact Nat.lt_succ_of_le (Nat.log_anti_left (by norm_num) (by norm_num))

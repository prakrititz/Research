theorem pow_search_int (x n : Int) :
    (∃ k, k < x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) ↔ (∃ k, k < Nat.log 2 x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) := by
  constructor
  · rintro ⟨k, _, hk1, hk⟩
    by_cases hn : 2 ≤ n.natAbs
    · refine ⟨k, ?_, hk1, hk⟩
      have h1 : n.natAbs ^ k = x.natAbs := by rw [← hk, Int.natAbs_pow]
      have h2 : 2 ^ k ≤ x.natAbs := h1 ▸ Nat.pow_le_pow_left hn k
      have := Nat.le_log_of_pow_le (by norm_num) h2
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = -1 by omega) with rfl | rfl | rfl
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [zero_pow (by omega)] at hk; rw [← hk]; norm_num
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [one_pow] at hk; rw [← hk]; norm_num
      · rcases Nat.even_or_odd k with he | ho
        · refine ⟨2, by omega, by omega, ?_⟩
          rw [he.neg_one_pow] at hk; rw [← hk]; norm_num
        · refine ⟨1, by omega, le_refl _, ?_⟩
          rw [ho.neg_one_pow] at hk; rw [← hk]; norm_num
  · rintro ⟨k, hk, hk1, h⟩
    refine ⟨k, ?_, hk1, h⟩
    have : Nat.log 2 x.natAbs ≤ x.natAbs := by
      rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
      · simp [h0]
      · exact le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_log_le_self 2 hp.ne')
    omega

theorem t (x n : Int) (h_precond : isSimplePower_precond x n) :
    isSimplePower_postcond x n (decide (x = 1) || (List.range (Nat.log 2 x.natAbs + 3)).any (fun k => decide (1 ≤ k ∧ n ^ k = x))) h_precond := by
  (try unfold isSimplePower_postcond isSimplePower_precond at *)
  rw [pow_search_int]
  simp [List.any_eq_true]

theorem pow_search_int_le (x n : Int) (B : Nat) (h1 : Nat.log 2 x.natAbs + 1 ≤ B) (h2 : 2 ≤ B)
    (hx : x ≠ 1 ∨ 3 ≤ B) (h3 : B ≤ x.natAbs + 3) :
    (∃ k, k < x.natAbs + 3 ∧ 1 ≤ k ∧ n ^ k = x) ↔ (∃ k, k < B ∧ 1 ≤ k ∧ n ^ k = x) := by
  constructor
  · rintro ⟨k, _, hk1, hk⟩
    by_cases hn : 2 ≤ n.natAbs
    · refine ⟨k, ?_, hk1, hk⟩
      have e1 : n.natAbs ^ k = x.natAbs := by rw [← hk, Int.natAbs_pow]
      have e2 : 2 ^ k ≤ x.natAbs := e1 ▸ Nat.pow_le_pow_left hn k
      have := Nat.le_log_of_pow_le (by norm_num) e2
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = -1 by omega) with rfl | rfl | rfl
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [zero_pow (by omega)] at hk; rw [← hk]; norm_num
      · refine ⟨1, by omega, le_refl _, ?_⟩
        rw [one_pow] at hk; rw [← hk]; norm_num
      · rcases Nat.even_or_odd k with he | ho
        · rw [he.neg_one_pow] at hk
          rcases hx with hx | hx
          · exact absurd hk.symm hx
          · exact ⟨2, by omega, by omega, by rw [← hk]; norm_num⟩
        · refine ⟨1, by omega, le_refl _, ?_⟩
          rw [ho.neg_one_pow] at hk; rw [← hk]; norm_num
  · rintro ⟨k, hk, hk1, h⟩
    exact ⟨k, by omega, hk1, h⟩

theorem log_le_self' (m : Nat) : Nat.log 2 m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h0 | hp
  · simp [h0]
  · exact le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_log_le_self 2 hp.ne')

theorem probe (x : Int) (n : Int) (h_precond : isSimplePower_precond x n) :
    isSimplePower_postcond x n (if x = 1 then true else decide (∃ k, (k < ((Nat.log 2 (x.natAbs + 1)) + 2)) ∧ ((1 ≤ k) ∧ ((n ^ k) = x)))) h_precond := by
  (try unfold isSimplePower_postcond isSimplePower_precond at *)
  by_cases _hx : x = 1
  · simp [_hx]
  · simp only [_hx, if_false, decide_eq_true_eq, false_or]
    rw [← pow_search_int_le]
    all_goals first | omega | (left; exact _hx) | (have := Nat.log_mono_right (b := 2) (show x.natAbs ≤ x.natAbs + 1 by omega); omega) | (have := log_le_self' (x.natAbs + 1); omega)

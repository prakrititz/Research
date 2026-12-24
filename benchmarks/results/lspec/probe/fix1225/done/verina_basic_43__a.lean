theorem t (n : Nat) (h_precond : sumOfFourthPowerOfOddNumbers_precond n) :
    sumOfFourthPowerOfOddNumbers_postcond n (n * (2 * n + 1) * (7 + 24 * n^3 - 12 * n^2 - 14 * n) / 15) h_precond := by
  (try unfold sumOfFourthPowerOfOddNumbers_postcond sumOfFourthPowerOfOddNumbers_precond at *)
  apply Nat.mul_div_cancel'
  have h1 : 12 * n ^ 2 + 14 * n ≤ 7 + 24 * n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · nlinarith [Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left h 3]
  apply Nat.dvd_of_mod_eq_zero
  have h2 : (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) = (7 + 24 * n ^ 3) - (12 * n ^ 2 + 14 * n) := by omega
  rw [h2]
  zify [h1]
  have hm : ∀ r : Nat, r < 15 → n % 15 = r → ((n : Int) * (2 * n + 1) * (7 + 24 * n ^ 3 - (12 * n ^ 2 + 14 * n))) % 15 = 0 := by
    intro r hr hn
    have : (n : Int) % 15 = r := by exact_mod_cast hn
    interval_cases r <;> simp [Int.mul_emod, Int.add_emod, Int.sub_emod, pow_succ, this]
  exact hm (n % 15) (Nat.mod_lt _ (by norm_num)) rfl

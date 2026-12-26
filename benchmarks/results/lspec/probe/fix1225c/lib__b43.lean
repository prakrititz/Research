/-- fifteen times the sum of the fourth powers of the first n odd numbers (closed form, by induction) -/
theorem sum_odd_fourth_int (n : Nat) :
    ((n : Int) * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n)) =
      15 * ((List.range n).map (fun i : Nat => (2 * (i : Int) + 1) ^ 4)).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination ih

/-- the closed form of the sum of the fourth powers of the first n odd numbers is divisible by 15 -/
theorem sum_odd_fourth_dvd (n : Nat) : 15 ∣ n * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) := by
  have h : 12 * n ^ 2 + 14 * n ≤ 7 + 24 * n ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
      nlinarith [h3, hn, Nat.mul_le_mul hn hn]
  have h1 : 12 * n ^ 2 ≤ 7 + 24 * n ^ 3 := by omega
  have h2 : 14 * n ≤ 7 + 24 * n ^ 3 - 12 * n ^ 2 := by omega
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  have := sum_odd_fourth_int n
  exact ⟨_, by linarith⟩

example (n : Nat) : 15 * (n * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) / 15) = n * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) :=
  Nat.mul_div_cancel' (sum_odd_fourth_dvd n)

/-- the square root of `A ≥ 0` rounded to hundredths, written as GPT-5.4 did for he_071: `m = isqrt ⌊10000 A⌋`, then
`m / 100` if `A ≤ (m / 100 + 1/200)²`, else `(m + 1) / 100` -/
theorem round_sqrt_hundredths_if (A : ℚ) (hA : 0 ≤ A) (r : ℚ)
    (hr : r = (let n := ⌊A * 10000⌋₊; let m := Nat.sqrt n;
      if A ≤ ((((m : ℚ)) / 100) + (1 / 200)) ^ 2 then ((m : ℚ)) / 100 else ((m + 1 : ℚ)) / 100)) :
    r ≥ 0 ∧ (r * 100).den = 1 ∧ (r < 1 / 200 ∨ (r - 1 / 200) ^ 2 ≤ A) ∧ A ≤ (r + 1 / 200) ^ 2 := by
  simp only at hr
  set N := ⌊A * 10000⌋₊ with hN
  set m := Nat.sqrt N with hm
  have h1 : (m : ℚ) ^ 2 ≤ A * 10000 := by
    have hsq : m * m ≤ N := Nat.sqrt_le N
    have hfl : (N : ℚ) ≤ A * 10000 := Nat.floor_le (by positivity)
    have : ((m * m : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hsq
    push_cast at this
    nlinarith
  have h2 : A * 10000 < ((m : ℚ) + 1) ^ 2 := by
    have hsq : N < (m + 1) * (m + 1) := Nat.lt_succ_sqrt N
    have hfl : A * 10000 < (N : ℚ) + 1 := Nat.lt_floor_add_one _
    have : ((N + 1 : ℕ) : ℚ) ≤ (((m + 1) * (m + 1) : ℕ) : ℚ) := by exact_mod_cast hsq
    push_cast at this
    nlinarith
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  split_ifs at hr with hc
  · subst hr
    refine ⟨by positivity, ?_, ?_, hc⟩
    · rw [div_mul_cancel₀ _ (by norm_num : (100 : ℚ) ≠ 0)]; exact Rat.den_natCast m
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · left; rw [h0]; norm_num
      · right
        have : (1 : ℚ) ≤ m := by exact_mod_cast h0
        nlinarith
  · subst hr
    push_neg at hc
    refine ⟨by positivity, ?_, Or.inr (by nlinarith), by nlinarith⟩
    rw [div_mul_cancel₀ _ (by norm_num : (100 : ℚ) ≠ 0)]
    exact_mod_cast Rat.den_natCast (m + 1)

set_option maxHeartbeats 400000 in
theorem probe (a : Rat) (b : Rat) (c : Rat) (h_precond : triangleArea71_precond a b c) (h1 : ¬ (((a + b) ≤ c) ∨ (((a + c) ≤ b) ∨ ((b + c) ≤ a)))) :
    (fun (r : Rat) => (r ≥ 0) ∧ (((r * 100).den = 1) ∧ (((r < (1 / 200)) ∨ (((r - (1 / 200)) ^ 2) ≤ (area2 a b c))) ∧ ((area2 a b c) ≤ ((r + (1 / 200)) ^ 2))))) (let x := area2 a b c; let n := ⌊x * 10000⌋₊; let m := Nat.sqrt n; if x ≤ (((((m : Rat)) / 100) + (1 / 200)) ^ 2) then ((m : Rat)) / 100 else ((m + 1 : Rat)) / 100) := by
  (try dsimp only)
  refine round_sqrt_hundredths_if _ ?_ _ rfl
  (try unfold area2); (try dsimp only); (try unfold triangleArea71_precond at *); (try push_neg at *); (try casesm* _ ∧ _); (try simp only [div_eq_mul_inv]); (repeat' apply mul_nonneg) <;> first | linarith | positivity

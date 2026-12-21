set_option maxHeartbeats 200000 in
theorem probe (a : Rat) (b : Rat) (c : Rat) (h_precond : triangleArea71_precond a b c) (h1 : ¬ (((a + b) ≤ c) ∨ (((a + c) ≤ b) ∨ ((b + c) ≤ a)))) :
    (fun (r : Rat) => (r ≥ 0) ∧ (((r * 100).den = 1) ∧ (((r < (1 / 200)) ∨ (((r - (1 / 200)) ^ 2) ≤ (area2 a b c))) ∧ ((area2 a b c) ≤ ((r + (1 / 200)) ^ 2))))) (let x := area2 a b c; let n := ⌊x * 10000⌋₊; let m := Nat.sqrt n; if x ≤ (((((m : Rat)) / 100) + (1 / 200)) ^ 2) then ((m : Rat)) / 100 else ((m + 1 : Rat)) / 100) := by
  (try dsimp only)
  refine Refine.round_sqrt_hundredths_if _ ?_ _ rfl
  (try unfold area2); (try dsimp only); (try unfold triangleArea71_precond at *); (try push_neg at *); (try casesm* _ ∧ _); (try simp only [div_eq_mul_inv]); (repeat' apply mul_nonneg) <;> first | linarith | positivity

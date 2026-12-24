theorem t (n : Nat) : decide (Nat.Prime n) = true ↔ primeSpec n := by
  (try simp only [primeSpec] at *)
  simp only [decide_eq_true_eq, Refine.prime_iff_trial] at *

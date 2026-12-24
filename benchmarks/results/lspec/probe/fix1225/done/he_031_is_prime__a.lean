theorem t (n : Nat) (h_precond : isPrime_precond n) : isPrime_postcond n (decide (Nat.Prime n)) h_precond := by
  (try unfold isPrime_postcond isPrime_precond at *)
  simp only [decide_eq_true_eq, Refine.prime_iff_trial] at *

theorem t (n : Nat) (h_precond : isPrime_precond n) : isPrime_postcond n (decide (Nat.Prime n)) h_precond := by
  (try unfold isPrime_postcond isPrime_precond at *)
  simp only [decide_eq_true_eq]
  rw [Refine.prime_iff_range'_all n (by omega)]
  refine ⟨id, fun h => ?_⟩
  simpa [List.all_eq_true, List.any_eq_true, and_assoc] using h

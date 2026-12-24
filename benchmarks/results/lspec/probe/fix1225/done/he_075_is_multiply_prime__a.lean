theorem t (a : Nat) (h_precond : isMultiplyPrime_precond a) :
    isMultiplyPrime_postcond a (decide ((Nat.primeFactorsList a).length = 3)) h_precond := by
  (try unfold isMultiplyPrime_postcond isMultiplyPrime_precond at *)
  simp only [decide_eq_true_eq]
  exact (Refine.three_primes_iff a).symm

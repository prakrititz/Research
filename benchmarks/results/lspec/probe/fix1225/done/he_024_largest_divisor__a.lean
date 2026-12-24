theorem t (n : Nat) (h_precond : largestDivisor_precond n) : largestDivisor_postcond n (n / Nat.minFac n) h_precond := by
  (try unfold largestDivisor_postcond largestDivisor_precond at *)
  exact Refine.div_minFac_largest n (by omega)

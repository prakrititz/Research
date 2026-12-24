theorem t (n : Nat) (h_precond : largestPrimeFactor_precond n) :
    largestPrimeFactor_postcond n ((Nat.primeFactorsList n).foldl max 0) h_precond := by
  (try unfold largestPrimeFactor_postcond largestPrimeFactor_precond at *)
  (try casesm* _ ∧ _)
  obtain ⟨_h1, _h2, _h3⟩ := Refine.maxPrimeFactor_spec n (by omega)
  exact ⟨_h1, _h2, fun q _ hq hd => _h3 q hq hd⟩

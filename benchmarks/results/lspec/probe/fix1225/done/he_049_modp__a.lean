theorem t (n p : Nat) (h_precond : modp_precond n p) : modp_postcond n p (Refine.powMod 2 n p) h_precond := by
  (try unfold modp_postcond modp_precond at *)
  exact Refine.powMod_eq 2 n p

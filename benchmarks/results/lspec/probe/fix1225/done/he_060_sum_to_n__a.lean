theorem t (n : Nat) (h_precond : sumToN_precond n) : sumToN_postcond n (n * (n + 1) / 2) h_precond := by
  (try unfold sumToN_postcond sumToN_precond at *)
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

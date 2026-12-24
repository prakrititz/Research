theorem t (n : Nat) (h_precond : sumOfSquaresOfFirstNOddNumbers_precond n) :
    sumOfSquaresOfFirstNOddNumbers_postcond n (n * (2 * n - 1) * (2 * n + 1) / 3) h_precond := by
  (try unfold sumOfSquaresOfFirstNOddNumbers_postcond sumOfSquaresOfFirstNOddNumbers_precond at *)
  simp

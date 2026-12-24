theorem t83 (n : Nat) (h_precond : startsOneEnds_precond n) :
    startsOneEnds_postcond n (if n = 1 then 1 else 18 * 10 ^ (n - 2)) h_precond := by
  have h := Refine.starts_ends_one n h_precond
  simp only [startsOneEnds_postcond]
  omega

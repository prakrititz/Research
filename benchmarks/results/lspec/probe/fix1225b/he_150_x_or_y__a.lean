theorem probe (n : Nat) (x : Int) (y : Int) (h_precond : xOrY_precond n x y) (h1 : (Nat.Prime n)) :
    xOrY_postcond n x y (x) h_precond := by
  (try unfold xOrY_postcond xOrY_precond at *)
  (try simp only [primeSpec] at *)
  simp only [Refine.prime_iff_trial] at *
  (try simp_all)
theorem probe2 (n : Nat) (x : Int) (y : Int) (h_precond : xOrY_precond n x y) (h1 : ¬ (Nat.Prime n)) :
    xOrY_postcond n x y (y) h_precond := by
  (try unfold xOrY_postcond xOrY_precond at *)
  (try simp only [primeSpec] at *)
  simp only [Refine.prime_iff_trial] at *
  (try simp_all)

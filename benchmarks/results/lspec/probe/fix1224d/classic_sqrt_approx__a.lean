theorem probe (N : ℚ) (e : ℚ) (k : Nat) (h_precond : sqrtApprox_precond N e) (h1i : (((((k : Rat)) * e) * (((k : Rat)) * e)) ≤ N)) (h1g : ((((((k : Rat)) + 1) * e) * ((((k : Rat)) + 1) * e)) ≤ N)) :
    (fun (k : Nat) => ((((k : Rat)) * e) * (((k : Rat)) * e)) ≤ N) ((k + 1)) ∧ (fun (k : Nat) => (⌊(N + 1) / e⌋₊ + 1) - k) ((k + 1)) < ((⌊(N + 1) / e⌋₊ + 1) - k) := by
  (try unfold sqrtApprox_precond at h_precond); (try casesm* _ ∧ _)
  (try dsimp only)
  refine ⟨by push_cast; first | assumption | linarith, ?_⟩
  have _hfl : k + 1 ≤ ⌊(N + 1) / e⌋₊ := Nat.le_floor (by
    push_cast
    rw [le_div_iff₀ (by assumption)]
    nlinarith [sq_nonneg ((((k : Rat)) + 1) * e - 1 / 2)])
  omega

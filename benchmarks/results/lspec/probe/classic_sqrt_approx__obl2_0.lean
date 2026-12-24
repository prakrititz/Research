/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case right
N e : ℚ
k : ℕ
h_precond : sqrtApprox_precond N e
h1i : ↑k * e * (↑k * e) ≤ N
h1g : (↑k + 1) * e * ((↑k + 1) * e) ≤ N
⊢ ⌊(N + 1) / e⌋₊ + 1 - (k + 1) < ⌊(N + 1) / e⌋₊ + 1 - k
-/
theorem probe (N : ℚ) (e : ℚ) (k : Nat) (h_precond : sqrtApprox_precond N e) (h1i : (((((k : Rat)) * e) * (((k : Rat)) * e)) ≤ N)) (h1g : ((((((k : Rat)) + 1) * e) * ((((k : Rat)) + 1) * e)) ≤ N)) :
    (fun (k : Nat) => ((((k : Rat)) * e) * (((k : Rat)) * e)) ≤ N) ((k + 1)) ∧ (fun (k : Nat) => (⌊(N + 1) / e⌋₊ + 1) - k) ((k + 1)) < ((⌊(N + 1) / e⌋₊ + 1) - k) := by
  sorry

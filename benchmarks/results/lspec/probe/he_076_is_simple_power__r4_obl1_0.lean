/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
x n : ℤ
h_precond : isSimplePower_precond x n
⊢ isSimplePower_postcond x n (if x = 1 then true else decide (∃ k < Nat.log 2 (x.natAbs + 1) + 2, 1 ≤ k ∧ n ^ k = x))
    h_precond
-/
theorem probe (x : Int) (n : Int) (h_precond : isSimplePower_precond x n) :
    isSimplePower_postcond x n (if x = 1 then true else decide (∃ k, (k < ((Nat.log 2 (x.natAbs + 1)) + 2)) ∧ ((1 ≤ k) ∧ ((n ^ k) = x)))) h_precond := by
  sorry

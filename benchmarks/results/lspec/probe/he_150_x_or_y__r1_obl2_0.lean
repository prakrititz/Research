/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case right
n : ℕ
x y : ℤ
h_precond : xOrY_precond n x y
h1 : Nat.Prime n
⊢ ¬primeSpec n → x = y
-/
theorem probe (n : Nat) (x : Int) (y : Int) (h_precond : xOrY_precond n x y) (h1 : (Nat.Prime n)) :
    xOrY_postcond n x y (x) h_precond := by
  sorry

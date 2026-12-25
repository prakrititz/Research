/- exit: on exit the invariant and the negated guard imply the postcondition
UNPROVED: no tactic of the cascade closes this
a := 0, k := 3, found := false
unsolved:
a : ℤ
k : ℕ
found : Bool
h_precond : iscube_precond a
h1i : found = true ↔ (∃ j < k, j ^ 3 = a.natAbs) ∧ k ≤ a.natAbs.sqrt + 2
h1g : ¬(k < a.natAbs.sqrt + 2 ∧ found = false)
⊢ iscube_postcond a found h_precond
-/
theorem probe (a : Int) (k : Nat) (found : Bool) (h_precond : iscube_precond a) (h1i : ((found = true) ↔ ((∃ j, (j < k) ∧ ((j ^ 3) = a.natAbs)) ∧ (k ≤ ((Nat.sqrt a.natAbs) + 2))))) (h1g : ¬ ((k < ((Nat.sqrt a.natAbs) + 2)) ∧ (found = false))) :
    iscube_postcond a (found) h_precond := by
  sorry

/- exit: on exit the invariant and the negated guard imply the postcondition
UNPROVED: the automation hit a Lean resource limit ((deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached); the statement itself is well-formed

unsolved:

-/
theorem probe (arr : Array Int) (i : Nat) (acc : Array Int) (h_precond : findEvenNumbers_precond arr) (h1i : ((i ≤ arr.size) ∧ (acc.toList = ((arr.toList.take i).filter isEven)))) (h1g : ¬ (i < arr.size)) :
    findEvenNumbers_postcond arr (acc) h_precond := by
  sorry

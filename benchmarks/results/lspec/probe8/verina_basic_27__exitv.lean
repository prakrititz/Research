/- exit: on exit the invariant and the negated guard imply the postcondition
UNPROVED: no tactic of the cascade closes this

unsolved:
s : String
i : ℕ
h_precond : findFirstRepeatedChar_precond s
h1i : i ≤ s.length ∧ List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (List.take i s.toList)
h1g : ¬(i < s.length ∧ s.toList[i]! ∉ List.take i s.toList)
⊢ findFirstRepeatedChar_postcond s (if i < s.toList.length then some s.toList[i]! else none) h_precond
-/
theorem probe (s : String) (i : Nat) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.toList.length) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i)))) (h1g : ¬ ((i < s.toList.length) ∧ (¬ (s.toList[i]! ∈ (s.toList.take i))))) :
    findFirstRepeatedChar_postcond s (if i < s.toList.length then some s.toList[i]! else none) h_precond := by
  sorry

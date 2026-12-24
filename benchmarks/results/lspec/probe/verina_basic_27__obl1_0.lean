/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
s : String
h_precond : findFirstRepeatedChar_precond s
⊢ findFirstRepeatedChar_postcond s
    (@obl1_0.match_1 (fun x => Option Char)
      (List.find? (fun i => decide (s.toList[i]! ∈ List.take i s.toList)) (List.range s.toList.length)) (fun _ => none)
      fun i => some s.toList[i]!)
    h_precond
-/
theorem probe (s : String) (h_precond : findFirstRepeatedChar_precond s) :
    findFirstRepeatedChar_postcond s (match (List.range s.toList.length).find? (fun i => decide (s.toList[i]! ∈ (s.toList.take i))) with | none => none | some i => some s.toList[i]!) h_precond := by
  sorry

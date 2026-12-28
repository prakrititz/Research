theorem probe (string : String) (h_precond : isNested_precond string) :
    isNested_postcond string ((List.range string.length).any (fun i => (List.range' 4 (((string.length - i) + 1) - 4)).any (fun len => (isBalancedSq ((string.toList.drop i).take len)) ∧ ((List.range' 1 (len - 1)).all (fun k => ¬ (isBalancedSq ((string.toList.drop i).take k))))))) h_precond := by
  (try unfold isNested_postcond); (try dsimp only)
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, Bool.decide_or, Bool.or_eq_true, String.length_toList, or_iff_not_imp_left, Nat.pos_iff_ne_zero, ne_eq, exists_prop, and_assoc]
  simp (config := { contextual := true }) (disch := omega) only [List.take_take, Nat.min_eq_left, and_true, true_and, implies_true]
  trace_state
  sorry

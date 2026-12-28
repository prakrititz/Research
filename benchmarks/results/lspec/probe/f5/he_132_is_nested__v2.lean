theorem probe (string : String) (h_precond : isNested_precond string) :
    isNested_postcond string ((List.range string.length).any (fun i => (List.range' 4 (((string.length - i) + 1) - 4)).any (fun len => (4 ≤ len) ∧ ((isBalancedSq ((string.toList.drop i).take len)) ∧ ((List.range len).all (fun k => ((0 < k) ∧ (k < len)) → (¬ (isBalancedSq ((string.toList.drop i).take k))))))))) h_precond := by
  (try unfold isNested_postcond); (try dsimp only)
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, Bool.decide_or, Bool.or_eq_true, String.length_toList, or_iff_not_imp_left, Nat.pos_iff_ne_zero, ne_eq, exists_prop, and_assoc]
  simp (config := { contextual := true }) only [List.take_take, min_eq_left_of_lt, Nat.min_eq_left, Nat.le_of_lt, and_true, true_and, implies_true]
  first
  | (refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ => ?_; constructor <;> (intro _h; refine ⟨by omega, ?_⟩ <;> try (refine ⟨by omega, ?_⟩)) <;> first | exact _h.2.2 | exact _h.2 | (refine ⟨_h.2.1, ?_⟩; exact _h.2.2.2) | aesop (add safe (by omega)))
  | (refine exists_congr fun _ => ?_; constructor <;> (intro _h; refine ⟨by omega, ?_⟩ <;> try (refine ⟨by omega, ?_⟩)) <;> first | exact _h.2.2 | exact _h.2 | (refine ⟨_h.2.1, ?_⟩; exact _h.2.2.2) | aesop (add safe (by omega)))

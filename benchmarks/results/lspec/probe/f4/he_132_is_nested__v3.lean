theorem probe (string : String) (h_precond : isNested_precond string) :
    isNested_postcond string ((List.range string.length).any (fun i => (List.range' 4 (((string.length - i) + 1) - 4)).any (fun l => (4 ≤ l) ∧ ((isBalancedSq ((string.toList.drop i).take l)) ∧ ((List.range l).all (fun k => (k = 0) ∨ (¬ (isBalancedSq (((string.toList.drop i).take l).take k))))))))) h_precond := by
  unfold isNested_postcond
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, Bool.decide_or, Bool.or_eq_true, String.length_toList]
  constructor
  · rintro ⟨i, hi, l, ⟨hl1, hl2⟩, h4, hb, hk⟩
    exact ⟨i, hi, l, by omega, h4, hb, fun k hk1 hk2 => (hk k hk1).resolve_left (by omega)⟩
  · rintro ⟨i, hi, l, hl, h4, hb, hk⟩
    exact ⟨i, hi, l, ⟨by omega, by omega⟩, h4, hb, fun k hk1 => if h0 : k = 0 then Or.inl h0 else Or.inr (hk k hk1 (by omega))⟩

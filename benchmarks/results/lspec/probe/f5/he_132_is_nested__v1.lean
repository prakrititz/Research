theorem probe (string : String) (h_precond : isNested_precond string) :
    isNested_postcond string ((List.range string.length).any (fun i => (List.range' 4 (((string.length - i) + 1) - 4)).any (fun len => (4 ≤ len) ∧ ((isBalancedSq ((string.toList.drop i).take len)) ∧ ((List.range len).all (fun k => ((0 < k) ∧ (k < len)) → (¬ (isBalancedSq ((string.toList.drop i).take k))))))))) h_precond := by
  unfold isNested_postcond
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq, List.take_take]
  refine exists_congr fun i => and_congr_right fun hi => exists_congr fun len => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, -, hb, hk⟩
    refine ⟨by omega, h1, hb, fun k hk1 hk0 => ?_⟩
    rw [Nat.min_eq_left (by omega)]
    exact hk k hk1 ⟨hk0, hk1⟩
  · rintro ⟨h1, h2, hb, hk⟩
    refine ⟨⟨h2, by omega⟩, h2, hb, fun k hk1 hk2 => ?_⟩
    have := hk k hk1 hk2.1
    rwa [Nat.min_eq_left (by omega)] at this

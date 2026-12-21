set_option maxHeartbeats 200000 in
theorem probe (value : String) (q : Rat) (h_precond : closestInteger_precond value) (h1 : q = parseDec value) (h3 : ¬ (q ≥ 0)) :
    closestInteger_postcond value (Rat.ceil (q - (1 / 2))) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only)
  (try rw [← h1])
  (try simp only [not_lt, not_le] at h3)
  (try have := Rat.le_ceil (x := (q - (1 / 2))))
  (try have := Rat.ceil_lt (x := (q - (1 / 2))))
  refine Refine.round_nearest_of _ _ ?_ ?_ ?_ ?_ <;> (try simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_sub, Nat.cast_add, Nat.cast_one]) <;> intros <;> linarith

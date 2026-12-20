set_option maxHeartbeats 200000 in
theorem probe2a (value : String) (q : ℚ) (h_precond : closestInteger_precond value) (h1 : q = parseDec value)
    (h3 : q ≥ 0) (h4 : ¬ (q - (((⌊q⌋₊ : Nat) : Rat))) < (1 / 2)) :
    closestInteger_postcond value (Int.ofNat (⌊q⌋₊ + 1)) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only)
  (try rw [← h1])
  (try simp only [not_lt, not_le] at h4)
  (try have := Nat.floor_le (show (0 : ℚ) ≤ q by linarith))
  (try have := Nat.lt_floor_add_one (q))
  (try have := Nat.cast_nonneg (α := ℚ) ⌊q⌋₊)
  refine Refine.round_nearest_of _ _ ?_ ?_ ?_ ?_ <;> (try simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_sub, Nat.cast_add, Nat.cast_one]) <;> intros <;> linarith

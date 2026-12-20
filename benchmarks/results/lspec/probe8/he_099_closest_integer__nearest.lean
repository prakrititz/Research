theorem round_nearest_of (q : ℚ) (r : ℤ) (hlo : (r : ℚ) - 1 / 2 ≤ q) (hhi : q ≤ (r : ℚ) + 1 / 2)
    (htlo : q = (r : ℚ) - 1 / 2 → (0 : ℚ) < r) (hthi : q = (r : ℚ) + 1 / 2 → (r : ℚ) < 0) :
    |q - (r : ℚ)| < 1 / 2 ∨ (|q - (r : ℚ)| = 1 / 2 ∧ |q| < |(r : ℚ)|) := by
  rcases lt_or_eq_of_le hlo with hlo | hlo <;> rcases lt_or_eq_of_le hhi with hhi | hhi
  · left; rw [abs_lt]; constructor <;> linarith
  · right; have hr := hthi hhi
    have hr' : r < 0 := by exact_mod_cast hr
    have hr1 : (r : ℚ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    refine ⟨by rw [hhi]; norm_num, ?_⟩
    rw [abs_of_neg hr]; rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · right; have hr := htlo hlo.symm
    have hr' : 0 < r := by exact_mod_cast hr
    have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    refine ⟨by rw [← hlo]; norm_num, ?_⟩
    rw [abs_of_pos hr]; rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  · exfalso; linarith

-- the engine's closer: floor facts for every ⌊X⌋₊, then the bounds by linarith
theorem probe (value : String) (q : ℚ) (h_precond : closestInteger_precond value) (h1 : q = parseDec value)
    (h3 : q ≥ 0) (h4 : (q - (((⌊q⌋₊ : Nat) : Rat))) < (1 / 2)) :
    closestInteger_postcond value (Int.ofNat ⌊q⌋₊) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only); (try subst_vars)
  simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_sub, Nat.cast_add, Nat.cast_one] at *
  (try have := Nat.floor_le (show (0 : ℚ) ≤ parseDec value by linarith))
  have := Nat.lt_floor_add_one (parseDec value)
  have := Nat.cast_nonneg (α := ℚ) ⌊parseDec value⌋₊
  refine round_nearest_of _ _ ?_ ?_ ?_ ?_ <;> (try push_cast) <;> intros <;> linarith

theorem probe2a (value : String) (q : ℚ) (h_precond : closestInteger_precond value) (h1 : q = parseDec value)
    (h3 : q ≥ 0) (h4 : ¬ (q - (((⌊q⌋₊ : Nat) : Rat))) < (1 / 2)) :
    closestInteger_postcond value (Int.ofNat (⌊q⌋₊ + 1)) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only)
  rw [← h1]
  (try simp only [not_lt, not_le] at h4)
  have _f1 := Nat.floor_le h3
  have _f2 := Nat.lt_floor_add_one q
  have _f3 := Nat.cast_nonneg (α := ℚ) ⌊q⌋₊
  refine round_nearest_of _ _ ?_ ?_ ?_ ?_ <;> (try simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one]) <;> intros <;> linarith

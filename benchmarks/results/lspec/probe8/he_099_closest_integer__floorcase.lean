-- GPT-5.4 (he8_1221) on he_099: q ≥ 0 and q - ⌊q⌋₊ < 1/2, so ⌊q⌋₊ is the nearest integer. Generic closer for the
-- "|q - r| < 1/2 ∨ (|q - r| = 1/2 ∧ |q| < |r|)" spec: floor facts, then the sign cases of the three absolute values
theorem probe (value : String) (q : ℚ) (h_precond : closestInteger_precond value) (h1 : q = parseDec value)
    (h3 : q ≥ 0) (h4 : (q - (((⌊q⌋₊ : Nat) : Rat))) < (1 / 2)) :
    closestInteger_postcond value (Int.ofNat ⌊q⌋₊) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only)
  rw [← h1]
  have _f1 := Nat.floor_le h3
  have _f2 := Nat.lt_floor_add_one q
  simp only [Int.ofNat_eq_coe, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_sub] at *
  rcases abs_cases (q - (⌊q⌋₊ : ℚ)) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases q with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases ((⌊q⌋₊ : ℚ)) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> simp only [e1, e2, e3] <;>
    first | (left; linarith) | (right; constructor <;> linarith) | (exfalso; linarith)

-- the other branch of the same design: q ≥ 0 and q - ⌊q⌋₊ ≥ 1/2, so ⌊q⌋₊ + 1 (ties go away from zero)
theorem probe2 (value : String) (q : ℚ) (h_precond : closestInteger_precond value) (h1 : q = parseDec value)
    (h3 : q ≥ 0) (h4 : ¬ (q - (((⌊q⌋₊ : Nat) : Rat))) < (1 / 2)) :
    closestInteger_postcond value (Int.ofNat (⌊q⌋₊ + 1)) h_precond := by
  (try unfold closestInteger_postcond); (try dsimp only)
  rw [← h1]
  have _f1 := Nat.floor_le h3
  have _f2 := Nat.lt_floor_add_one q
  push_neg at h4
  simp only [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one] at *
  rcases lt_or_eq_of_le h4 with h4 | h4 <;>
  rcases abs_cases (q - ((⌊q⌋₊ : ℚ) + 1)) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases q with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases ((⌊q⌋₊ : ℚ) + 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> simp only [e1, e2, e3] <;>
    first | (left; linarith) | (right; constructor <;> linarith) | (exfalso; linarith)

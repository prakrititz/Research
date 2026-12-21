/-- the other trial-division step, when `¬ d ∣ rem` (he_025): `(d + 1, rem, fs)` keeps the invariant; a remainder that is
neither 1 nor prime has all its prime factors above `d`, so it is at least `(d + 1) * (d + 1)` -/
theorem trial_div_skip (d rem : ℕ) (fs : List ℕ)
    (h4 : d ≥ 2) (h5 : ∀ p ∈ fs, p ≤ d) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem) (hg : d * d ≤ rem) (hnd : ¬ d ∣ rem) :
    (d + 1 ≥ 2) ∧ (∀ p ∈ fs, p ≤ d + 1) ∧ (rem = 1 ∨ Nat.Prime rem ∨ (d + 1) * (d + 1) ≤ rem) ∧
    (∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ rem) ∧ (rem - (d + 1) < rem - d) := by
  have hnk : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ rem := by
    intro k hk1 hk2 hk
    rcases Nat.lt_or_ge k d with h | h
    · exact h8 k hk1 h hk
    · have : k = d := by omega
      exact hnd (this ▸ hk)
  have hdr : d < rem := by nlinarith
  refine ⟨by omega, fun p hp => by have := h5 p hp; omega, ?_, hnk, by omega⟩
  by_cases hpr : Nat.Prime rem
  · exact Or.inr (Or.inl hpr)
  · right; right
    have hpos : 0 < rem := by nlinarith
    have hm := Nat.minFac_sq_le_self hpos hpr
    have hmp : rem.minFac ≥ d + 1 := by
      by_contra hlt
      have h2le : 2 ≤ rem.minFac := (Nat.minFac_prime (by nlinarith)).two_le
      exact hnk _ h2le (by omega) (Nat.minFac_dvd _)
    nlinarith

set_option maxHeartbeats 400000 in
theorem probe (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((d ≥ 2) ∧ ((∀ p ∈ fs, p ≤ d) ∧ (((rem ≠ 1) → (∀ p ∈ fs, p ≤ rem)) ∧ (((rem = 1) ∨ ((Nat.Prime rem) ∨ ((d * d) ≤ rem))) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))))) (h1g : ((d * d) ≤ rem)) (h3 : ¬ (d ∣ rem)) :
    (fun (d : Nat) (rem : Nat) (fs : List Nat) => ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((d ≥ 2) ∧ ((∀ p ∈ fs, p ≤ d) ∧ (((rem ≠ 1) → (∀ p ∈ fs, p ≤ rem)) ∧ (((rem = 1) ∨ ((Nat.Prime rem) ∨ ((d * d) ≤ rem))) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))))) (((d + 1, (rem, fs)))).1 (((d + 1, (rem, fs)))).2.1 (((d + 1, (rem, fs)))).2.2 ∧ (fun (d : Nat) (rem : Nat) (fs : List Nat) => rem - d) (((d + 1, (rem, fs)))).1 (((d + 1, (rem, fs)))).2.1 (((d + 1, (rem, fs)))).2.2 < (rem - d) := by
  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := trial_div_skip d rem fs (by first | assumption | exact h1i.1 | exact h1i | exact h1i.2.1 | exact h1i.2 | exact h1i.2.2.1 | exact h1i.2.2 | exact h1i.2.2.2.1 | exact h1i.2.2.2 | exact h1i.2.2.2.2.1 | exact h1i.2.2.2.2 | exact h1i.2.2.2.2.2.1 | exact h1i.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2.2) (by first | assumption | exact h1i.1 | exact h1i | exact h1i.2.1 | exact h1i.2 | exact h1i.2.2.1 | exact h1i.2.2 | exact h1i.2.2.2.1 | exact h1i.2.2.2 | exact h1i.2.2.2.2.1 | exact h1i.2.2.2.2 | exact h1i.2.2.2.2.2.1 | exact h1i.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2.2) (by first | assumption | exact h1i.1 | exact h1i | exact h1i.2.1 | exact h1i.2 | exact h1i.2.2.1 | exact h1i.2.2 | exact h1i.2.2.2.1 | exact h1i.2.2.2 | exact h1i.2.2.2.2.1 | exact h1i.2.2.2.2 | exact h1i.2.2.2.2.2.1 | exact h1i.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2.2) (by assumption) (by assumption)
  (try dsimp only)
  (repeat' apply And.intro) <;> first | exact _s1 | exact _s2 | exact _s3 | exact _s4 | exact _s5 | (first | assumption | exact h1i.1 | exact h1i | exact h1i.2.1 | exact h1i.2 | exact h1i.2.2.1 | exact h1i.2.2 | exact h1i.2.2.2.1 | exact h1i.2.2.2 | exact h1i.2.2.2.2.1 | exact h1i.2.2.2.2 | exact h1i.2.2.2.2.2.1 | exact h1i.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2 | exact h1i.2.2.2.2.2.2.2.2.1 | exact h1i.2.2.2.2.2.2.2.2) | omega

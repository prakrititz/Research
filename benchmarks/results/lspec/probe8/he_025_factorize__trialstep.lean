/-- one step of trial division when `d ∣ rem` (he_025, GPT-5.4's design): the invariant "factors found so far are prime,
sorted, at most `d`; no `k` in `[2, d)` divides `rem`" carries over to `(d, rem / d, fs ++ [d])`, and the remainder left
is 1, a prime, or at least `d * d` -/
theorem trial_div_step (n d rem : ℕ) (fs : List ℕ)
    (h1 : fs.prod * rem = n) (h2 : ∀ p ∈ fs, Nat.Prime p)
    (h3 : ∀ i, i < fs.length - 1 → fs[i]! ≤ fs[i + 1]!) (h4 : d ≥ 2) (h5 : ∀ p ∈ fs, p ≤ d)
    (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem) (hg : d * d ≤ rem) (hdv : d ∣ rem) :
    ((fs ++ [d]).prod * (rem / d) = n) ∧ (∀ p ∈ fs ++ [d], Nat.Prime p) ∧
    (∀ i, i < (fs ++ [d]).length - 1 → (fs ++ [d])[i]! ≤ (fs ++ [d])[i + 1]!) ∧ (d ≥ 2) ∧
    (∀ p ∈ fs ++ [d], p ≤ d) ∧ (rem / d ≠ 1 → ∀ p ∈ fs ++ [d], p ≤ rem / d) ∧
    (rem / d = 1 ∨ Nat.Prime (rem / d) ∨ d * d ≤ rem / d) ∧
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ rem / d) ∧ (rem / d - d < rem - d) := by
  have hq : d ≤ rem / d := (Nat.le_div_iff_mul_le (by omega)).mpr hg
  have hqd : rem / d ∣ rem := Nat.div_dvd_of_dvd hdv
  have hnq : ∀ k, 2 ≤ k → k < d → ¬ k ∣ rem / d := fun k hk1 hk2 hk => h8 k hk1 hk2 (dvd_trans hk hqd)
  have hdp : Nat.Prime d := by
    rw [Nat.prime_def_lt]
    refine ⟨h4, fun m hm hmd => ?_⟩
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · simp at hmd; omega
      · rfl
    · exact absurd (dvd_trans hmd hdv) (h8 m h hm)
  refine ⟨?_, ?_, ?_, h4, ?_, ?_, ?_, hnq, ?_⟩
  · rw [List.prod_append, List.prod_singleton, mul_assoc, Nat.mul_div_cancel' hdv]; exact h1
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact h2 p h
    · simp at h; subst h; exact hdp
  · intro i hi
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi
    rw [Refine.getElem_bang_append_lt fs [d] i hi]
    by_cases hi1 : i + 1 < fs.length
    · rw [Refine.getElem_bang_append_lt fs [d] (i + 1) hi1]; exact h3 i (by omega)
    · have : i + 1 = fs.length := by omega
      rw [this, Refine.getElem_bang_append_length]
      exact h5 _ (Refine.getElem_bang_mem fs i hi)
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact h5 p h
    · simp at h; omega
  · intro _ p hp
    rcases List.mem_append.mp hp with h | h
    · exact le_trans (h5 p h) hq
    · simp at h; omega
  · by_cases hpr : Nat.Prime (rem / d)
    · exact Or.inr (Or.inl hpr)
    · right; right
      have hpos : 0 < rem / d := by omega
      have hm := Nat.minFac_sq_le_self hpos hpr
      have hmp : (rem / d).minFac ≥ d := by
        by_contra hlt
        have h2le : 2 ≤ (rem / d).minFac := (Nat.minFac_prime (by omega)).two_le
        exact hnq _ h2le (by omega) (Nat.minFac_dvd _)
      nlinarith
  · have : rem / d < rem := Nat.div_lt_self (by nlinarith) (by omega)
    omega

set_option maxHeartbeats 400000 in
theorem probe (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((d ≥ 2) ∧ ((∀ p ∈ fs, p ≤ d) ∧ (((rem ≠ 1) → (∀ p ∈ fs, p ≤ rem)) ∧ (((rem = 1) ∨ ((Nat.Prime rem) ∨ ((d * d) ≤ rem))) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))))) (h1g : ((d * d) ≤ rem)) (h3 : (d ∣ rem)) :
    (fun (d : Nat) (rem : Nat) (fs : List Nat) => ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((d ≥ 2) ∧ ((∀ p ∈ fs, p ≤ d) ∧ (((rem ≠ 1) → (∀ p ∈ fs, p ≤ rem)) ∧ (((rem = 1) ∨ ((Nat.Prime rem) ∨ ((d * d) ≤ rem))) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))))) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 ∧ (fun (d : Nat) (rem : Nat) (fs : List Nat) => rem - d) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 < (rem - d) := by
  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := trial_div_step n d rem fs h1i.1 h1i.2.1 h1i.2.2.1 h1i.2.2.2.1 h1i.2.2.2.2.1 h1i.2.2.2.2.2.2.2 h1g h3
  (try dsimp only)
  (repeat' apply And.intro) <;> first | exact _t1 | exact _t2 | exact _t3 | exact _t4 | exact _t5 | exact _t6 | exact _t7 | exact _t8 | exact _t9 | omega | assumption

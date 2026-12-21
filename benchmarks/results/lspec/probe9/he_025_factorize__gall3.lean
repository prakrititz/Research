set_option maxHeartbeats 200000 in
theorem probe_he3step (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (h1g : ((d * d) ≤ rem)) (h3 : (d ∣ rem)) :
    (fun (d : Nat) (rem : Nat) (fs : List Nat) => ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 ∧ (fun (d : Nat) (rem : Nat) (fs : List Nat) => (rem - d)) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 < (rem - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step n d rem fs (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux d rem (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _t1 _t2 _t3 _t4 _t5 _t6 _t7 _t8 _t9)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega | (apply _t6; omega)

set_option maxHeartbeats 200000 in
theorem probe_he3skip (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (h1g : ((d * d) ≤ rem)) (h3 : ¬ (d ∣ rem)) :
    (fun (d : Nat) (rem : Nat) (fs : List Nat) => ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (((d + 1, (rem, fs)))).1 (((d + 1, (rem, fs)))).2.1 (((d + 1, (rem, fs)))).2.2 ∧ (fun (d : Nat) (rem : Nat) (fs : List Nat) => (rem - d)) (((d + 1, (rem, fs)))).1 (((d + 1, (rem, fs)))).2.1 (((d + 1, (rem, fs)))).2.2 < (rem - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip d rem fs (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux d rem (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _s1 _s2 _s3 _s4 _s5)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega

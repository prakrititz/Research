
theorem prod_mul_pos (fs : List ℕ) (m n : ℕ) (h : fs.prod * m = n) (hn : 1 ≤ n) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at h; omega
  · exact h0

theorem trial_no_div_ge (d m : ℕ) (hm : 2 ≤ m) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m) : d ≤ m := by
  by_contra h
  exact h8 m hm (by omega) dvd_rfl

theorem trial_no_div_prime (d m : ℕ) (hm : 1 ≤ m) (h8 : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m) (hg : m < d * d) :
    m = 1 ∨ Nat.Prime m := by
  by_cases h1 : m = 1
  · exact Or.inl h1
  · right
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have h2le : 2 ≤ m.minFac := (Nat.minFac_prime h1).two_le
    have hlt : m.minFac < d := by
      by_contra hge
      push_neg at hge
      have := Nat.mul_le_mul hge hge
      rw [sq] at hsq
      omega
    exact h8 _ h2le hlt (Nat.minFac_dvd _)

theorem factor_append (n m : ℕ) (fs : List ℕ) (h1 : fs.prod * m = n) (h2 : ∀ p ∈ fs, Nat.Prime p)
    (h3 : ∀ i, i < fs.length - 1 → fs[i]! ≤ fs[i + 1]!) (hp : Nat.Prime m) (hle : ∀ p ∈ fs, p ≤ m) :
    (fs ++ [m]).prod = n ∧ (∀ p ∈ fs ++ [m], Nat.Prime p) ∧
    (∀ i, i < (fs ++ [m]).length - 1 → (fs ++ [m])[i]! ≤ (fs ++ [m])[i + 1]!) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.prod_append, List.prod_singleton]; exact h1
  · intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · exact h2 p h
    · simp at h; subst h; exact hp
  · intro i hi
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi
    rw [Refine.getElem_bang_append_lt fs [m] i hi]
    by_cases hi1 : i + 1 < fs.length
    · rw [Refine.getElem_bang_append_lt fs [m] (i + 1) hi1]; exact h3 i (by omega)
    · have : i + 1 = fs.length := by omega
      rw [this, Refine.getElem_bang_append_length]
      exact hle _ (Refine.getElem_bang_mem fs i hi)

theorem trial_div_aux (d m : ℕ) (h4 : d ≥ 2) (hg : d * d ≤ m) : m / d < m ∧ d ≤ m / d ∧ d ≤ m := by
  have hq : d ≤ m / d := (Nat.le_div_iff_mul_le (by omega)).mpr hg
  exact ⟨Nat.div_lt_self (by nlinarith) (by omega), hq, by nlinarith⟩

set_option maxHeartbeats 400000 in
theorem probe_he3exit (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : (((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem)))))))))) (h1g : ¬ ((d * d) ≤ rem)) :
    factorize_postcond n (if rem = 1 then fs else fs ++ [rem]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ rem := prod_mul_pos fs rem n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ rem := trial_no_div_ge d rem (by omega) (by assumption)
    have _hp : Nat.Prime rem := by
      first
        | exact (trial_no_div_prime d rem _m1 (by assumption) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬rem = 1 → rem < d› _hm1; omega)
    exact factor_append n rem fs (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬rem = 1 → ∀ p ∈ fs, p ≤ rem› _hm1 | (intro p hp; have := ‹∀ p ∈ fs, p ≤ d› p hp; omega))

set_option maxHeartbeats 400000 in
theorem probe_he2exit (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ¬ ((d * d) ≤ m)) :
    factorize_postcond n (if m = 1 then acc else acc ++ [m]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ m := prod_mul_pos acc m n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ m := trial_no_div_ge d m (by omega) (by assumption)
    have _hp : Nat.Prime m := by
      first
        | exact (trial_no_div_prime d m _m1 (by assumption) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega)
    exact factor_append n m acc (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬m = 1 → ∀ p ∈ acc, p ≤ m› _hm1 | (intro p hp; have := ‹∀ p ∈ acc, p ≤ d› p hp; omega))

set_option maxHeartbeats 400000 in
theorem probe_he8exit (n : Nat) (m : Nat) (d : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : (m ≥ 1) ∧ ((d ≥ 2) ∧ (((fs.prod * m) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, ((m ≠ 1) → (p ≤ m))) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ (k ∣ m)))))))) (h1g : ¬ ((m ≠ 1) ∧ (d ≤ m))) :
    factorize_postcond n (if m = 1 then fs else fs ++ [m]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ m := prod_mul_pos fs m n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ m := trial_no_div_ge d m (by omega) (by assumption)
    have _hp : Nat.Prime m := by
      first
        | exact (trial_no_div_prime d m _m1 (by assumption) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega)
    exact factor_append n m fs (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬m = 1 → ∀ p ∈ fs, p ≤ m› _hm1 | (intro p hp; have := ‹∀ p ∈ fs, p ≤ d› p hp; omega))

set_option maxHeartbeats 400000 in
theorem probe_he2step (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ((d * d) ≤ m)) (h5 : ((m % d) = 0)) :
    (fun (d : Nat) (m : Nat) (acc : List Nat) => (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (((d, (m / d, acc ++ [d])))).1 (((d, (m / d, acc ++ [d])))).2.1 (((d, (m / d, acc ++ [d])))).2.2 ∧ (fun (d : Nat) (m : Nat) (acc : List Nat) => ((m + 1) - d)) (((d, (m / d, acc ++ [d])))).1 (((d, (m / d, acc ++ [d])))).2.1 (((d, (m / d, acc ++ [d])))).2.2 < ((m + 1) - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step n d m acc (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := trial_div_aux d m (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _t1 _t2 _t3 _t4 _t5 _t6 _t7 _t8 _t9)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega | (apply _t6; omega)

set_option maxHeartbeats 400000 in
theorem probe_he2skip (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ((d * d) ≤ m)) (h5 : ¬ ((m % d) = 0)) :
    (fun (d : Nat) (m : Nat) (acc : List Nat) => (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (((d + 1, (m, acc)))).1 (((d + 1, (m, acc)))).2.1 (((d + 1, (m, acc)))).2.2 ∧ (fun (d : Nat) (m : Nat) (acc : List Nat) => ((m + 1) - d)) (((d + 1, (m, acc)))).1 (((d + 1, (m, acc)))).2.1 (((d + 1, (m, acc)))).2.2 < ((m + 1) - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip d m acc (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := trial_div_aux d m (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _s1 _s2 _s3 _s4 _s5)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega

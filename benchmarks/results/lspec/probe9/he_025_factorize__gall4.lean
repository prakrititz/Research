set_option maxHeartbeats 200000 in
theorem probe_he2bexit (n : Nat) (m : Nat) (q : Nat) (d : Nat) (k : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3 : ¬ (Nat.Prime n)) (h5 : (m ∣ n) ∧ ((2 ≤ m) ∧ (m < n))) (h7 : q = n / m) (h10 : ¬ (Nat.Prime m)) (h13 : ∃ d, (d < m) ∧ ((d ∣ m) ∧ (2 ≤ d))) (h14i : ((fs.prod * k) = m) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, p ≤ k) ∧ ((2 ≤ d) ∧ (∀ x, ((x < d) ∧ (2 ≤ x)) → (¬ (x ∣ k)))))))) (h14g : ¬ (d ≤ k)) :
    (fun (fm : List Nat) => (fm.prod = m) ∧ ((∀ p ∈ fm, Nat.Prime p) ∧ (∀ i, (i < (fm.length - 1)) → (fm[i]! ≤ fm[i + 1]!)))) (fs ++ (if k = 1 then [] else [k])) := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *); (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ k := Refine.prod_mul_pos fs k m (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one, List.append_nil] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ k := Refine.trial_no_div_ge d k (by omega) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ k› _x _h2 _h1))
    have _hp : Nat.Prime k := by
      first
        | exact (Refine.trial_no_div_prime d k _m1 (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ k› _x _h2 _h1)) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬k = 1 → k < d› _hm1; omega)
        | (exfalso; omega)
    exact Refine.factor_append m k fs (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬k = 1 → ∀ p ∈ fs, p ≤ k› _hm1 | (intro p hp; exact ‹∀ p ∈ fs, ¬k = 1 → p ≤ k› p hp _hm1) | (intro p hp; have := ‹∀ p ∈ fs, p ≤ d› p hp; omega) | (exfalso; have := ‹¬k = 1 → k < d› _hm1; omega))

set_option maxHeartbeats 200000 in
theorem probe_he3exit (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : (((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem)))))))))) (h1g : ¬ ((d * d) ≤ rem)) :
    factorize_postcond n (if rem = 1 then fs else fs ++ [rem]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *); (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ rem := Refine.prod_mul_pos fs rem n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one, List.append_nil] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ rem := Refine.trial_no_div_ge d rem (by omega) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ rem› _x _h2 _h1))
    have _hp : Nat.Prime rem := by
      first
        | exact (Refine.trial_no_div_prime d rem _m1 (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ rem› _x _h2 _h1)) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬rem = 1 → rem < d› _hm1; omega)
        | (exfalso; omega)
    exact Refine.factor_append n rem fs (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬rem = 1 → ∀ p ∈ fs, p ≤ rem› _hm1 | (intro p hp; exact ‹∀ p ∈ fs, ¬rem = 1 → p ≤ rem› p hp _hm1) | (intro p hp; have := ‹∀ p ∈ fs, p ≤ d› p hp; omega) | (exfalso; have := ‹¬rem = 1 → rem < d› _hm1; omega))

set_option maxHeartbeats 200000 in
theorem probe_he2exit (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ¬ ((d * d) ≤ m)) :
    factorize_postcond n (if m = 1 then acc else acc ++ [m]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *); (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ m := Refine.prod_mul_pos acc m n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one, List.append_nil] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ m := Refine.trial_no_div_ge d m (by omega) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1))
    have _hp : Nat.Prime m := by
      first
        | exact (Refine.trial_no_div_prime d m _m1 (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1)) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega)
        | (exfalso; omega)
    exact Refine.factor_append n m acc (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬m = 1 → ∀ p ∈ acc, p ≤ m› _hm1 | (intro p hp; exact ‹∀ p ∈ acc, ¬m = 1 → p ≤ m› p hp _hm1) | (intro p hp; have := ‹∀ p ∈ acc, p ≤ d› p hp; omega) | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega))

set_option maxHeartbeats 200000 in
theorem probe_he8exit (n : Nat) (m : Nat) (d : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : (m ≥ 1) ∧ ((d ≥ 2) ∧ (((fs.prod * m) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, ((m ≠ 1) → (p ≤ m))) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ (k ∣ m))))))))) (h1g : ¬ ((m ≠ 1) ∧ (d ≤ m))) :
    factorize_postcond n (if m = 1 then fs else fs ++ [m]) h_precond := by
  (try unfold factorize_postcond at *); (try unfold factorize_precond at *); (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  have _m1 : 1 ≤ m := Refine.prod_mul_pos fs m n (by assumption) (by first | assumption | omega)
  split_ifs with _hm1
  · subst _hm1; simp only [mul_one, List.append_nil] at *; exact ⟨by assumption, by assumption, by assumption⟩
  · have _hd : d ≤ m := Refine.trial_no_div_ge d m (by omega) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1))
    have _hp : Nat.Prime m := by
      first
        | exact (Refine.trial_no_div_prime d m _m1 (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1)) (by assumption)).resolve_left _hm1
        | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega)
        | (exfalso; omega)
    exact Refine.factor_append n m fs (by assumption) (by assumption) (by assumption) _hp
      (by first | assumption | exact ‹¬m = 1 → ∀ p ∈ fs, p ≤ m› _hm1 | (intro p hp; exact ‹∀ p ∈ fs, ¬m = 1 → p ≤ m› p hp _hm1) | (intro p hp; have := ‹∀ p ∈ fs, p ≤ d› p hp; omega) | (exfalso; have := ‹¬m = 1 → m < d› _hm1; omega))

set_option maxHeartbeats 200000 in
theorem probe_he2step (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ((d * d) ≤ m)) (h5 : ((m % d) = 0)) :
    (fun (d : Nat) (m : Nat) (acc : List Nat) => (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (((d, (m / d, acc ++ [d])))).1 (((d, (m / d, acc ++ [d])))).2.1 (((d, (m / d, acc ++ [d])))).2.2 ∧ (fun (d : Nat) (m : Nat) (acc : List Nat) => ((m + 1) - d)) (((d, (m / d, acc ++ [d])))).1 (((d, (m / d, acc ++ [d])))).2.1 (((d, (m / d, acc ++ [d])))).2.2 < ((m + 1) - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step n d m acc (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1)) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux d m (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _t1 _t2 _t3 _t4 _t5 _t6 _t7 _t8 _t9)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega | (apply _t6; omega)

set_option maxHeartbeats 200000 in
theorem probe_he2skip (n : Nat) (d : Nat) (m : Nat) (acc : List Nat) (h_precond : factorize_precond n) (h1 : ¬ (n = 1)) (h3i : (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (h3g : ((d * d) ≤ m)) (h5 : ¬ ((m % d) = 0)) :
    (fun (d : Nat) (m : Nat) (acc : List Nat) => (2 ≤ d) ∧ (((acc.prod * m) = n) ∧ ((∀ p ∈ acc, Nat.Prime p) ∧ ((∀ i, (i < (acc.length - 1)) → (acc[i]! ≤ acc[i + 1]!)) ∧ ((∀ p ∈ acc, p ≤ d) ∧ (∀ k, ((2 ≤ k) ∧ (k < d)) → (¬ ((m % k) = 0)))))))) (((d + 1, (m, acc)))).1 (((d + 1, (m, acc)))).2.1 (((d + 1, (m, acc)))).2.2 ∧ (fun (d : Nat) (m : Nat) (acc : List Nat) => ((m + 1) - d)) (((d + 1, (m, acc)))).1 (((d + 1, (m, acc)))).2.1 (((d + 1, (m, acc)))).2.2 < ((m + 1) - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip d m acc (by assumption) (by assumption) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ m› _x _h2 _h1)) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux d m (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _s1 _s2 _s3 _s4 _s5)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega

set_option maxHeartbeats 200000 in
theorem probe_he3step (n : Nat) (d : Nat) (rem : Nat) (fs : List Nat) (h_precond : factorize_precond n) (h1i : ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (h1g : ((d * d) ≤ rem)) (h3 : (d ∣ rem)) :
    (fun (d : Nat) (rem : Nat) (fs : List Nat) => ((fs.prod * rem) = n) ∧ ((∀ p ∈ fs, Nat.Prime p) ∧ ((∀ i, (i < (fs.length - 1)) → (fs[i]! ≤ fs[i + 1]!)) ∧ ((∀ p ∈ fs, (p ≤ d) ∧ (p ≤ rem)) ∧ ((d ≥ 2) ∧ (∀ k, (2 ≤ k) → ((k < d) → (¬ (k ∣ rem))))))))) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 ∧ (fun (d : Nat) (rem : Nat) (fs : List Nat) => (rem - d)) (((d, (rem / d, fs ++ [d])))).1 (((d, (rem / d, fs ++ [d])))).2.1 (((d, (rem / d, fs ++ [d])))).2.2 < (rem - d) := by
  (try unfold factorize_precond at *)
  (try dsimp only)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt, ← Nat.dvd_iff_mod_eq_zero] at *)
  (try casesm* _ ∧ _)
  obtain ⟨_t1, _t2, _t3, _t4, _t5, _t6, _t7, _t8, _t9⟩ := Refine.trial_div_step n d rem fs (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ rem› _x _h2 _h1)) (by assumption) (by assumption)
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
  obtain ⟨_s1, _s2, _s3, _s4, _s5⟩ := Refine.trial_div_skip d rem fs (by assumption) (by assumption) (by first | assumption | (intro _x _h1 _h2; exact ‹∀ x, x < d → 2 ≤ x → ¬x ∣ rem› _x _h2 _h1)) (by assumption) (by assumption)
  obtain ⟨_a1, _a2, _a3⟩ := Refine.trial_div_aux d rem (by assumption) (by assumption)
  (try simp only [and_imp, imp_and, forall_and, ne_eq, not_le, not_and, ge_iff_le, gt_iff_lt] at _s1 _s2 _s3 _s4 _s5)
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | assumption | omega

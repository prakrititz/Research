-- GPT-5.4 (he8_1221) first reply on he_059: the largest q ≤ n that is prime and divides n, as `max(filter)`
theorem probe (n : Nat) (h_precond : largestPrimeFactor_precond n) :
    largestPrimeFactor_postcond n (((List.range (n + 1)).filter (fun q => (Nat.Prime q) ∧ (q ∣ n))).max?.get!) h_precond := by
  have _hne : ((List.range (n + 1)).filter (fun q => (Nat.Prime q) ∧ (q ∣ n))) ≠ [] := by
    first
    | (obtain ⟨_p, _hp, _hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by (try unfold largestPrimeFactor_precond at h_precond); omega)
       have _hpn := Nat.le_of_dvd (by (try unfold largestPrimeFactor_precond at h_precond); omega) _hpd
       exact List.ne_nil_of_mem (a := _p) (by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, _hp, _hpd⟩))
    | simp_all
  obtain ⟨_hm, _hle⟩ := Refine.max_get_spec _ _hne
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at _hm _hle
  (try unfold largestPrimeFactor_postcond)
  (repeat' apply And.intro) <;>
    first
    | exact _hm.2.1
    | exact _hm.2.2
    | exact _hm.2
    | (intro _q _h1 _h2 _h3; exact _hle _q ⟨_h1, _h2, _h3⟩)
    | (intros; apply _hle; simp_all)

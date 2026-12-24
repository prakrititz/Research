namespace Refine

/-- primality as trial division by every number below `n` (how HumanEval states it); `decide (Nat.Prime n)` computes
it with `Nat.minFac`, trying divisors up to √n only -/
theorem prime_iff_trial (n : Nat) : Nat.Prime n ↔ (n ≥ 2 ∧ ∀ d, d < n → d ≥ 2 → n % d ≠ 0) := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd hd2 hmod => ?_⟩
    have := h d hd (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    rcases Nat.lt_or_ge m 2 with h' | h'
    · interval_cases m
      · rw [Nat.zero_dvd] at hdvd; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (h m hm h')

theorem prime_iff_range'_all (n : Nat) (hn : n ≥ 2) :
    Nat.Prime n ↔ (List.range' 2 (n - 2)).all (fun k => decide (n % k ≠ 0)) = true := by
  rw [prime_iff_trial, List.all_eq_true]
  simp only [List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩ x ⟨i, hi, rfl⟩
    exact h _ (by omega) (by omega)
  · intro h
    refine ⟨hn, fun d hd hd2 => h d ⟨d - 2, by omega, by omega⟩⟩

/-- the largest proper divisor of `n > 1`: `n / minFac n` (minFac tries divisors up to √n) -/
theorem div_minFac_largest (n : Nat) (hn : n > 1) :
    n / n.minFac > 0 ∧ n / n.minFac < n ∧ n % (n / n.minFac) = 0 ∧
      ∀ d, d < n → n / n.minFac < d → n % d ≠ 0 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 := hp.two_le
  have hdvd := Nat.minFac_dvd n
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < n.minFac := by omega
  have hqd : n / n.minFac = q := by nth_rewrite 1 [hq]; exact Nat.mul_div_cancel_left q hpos
  rw [hqd]
  have hq0 : q > 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hq; omega
    · exact h
  refine ⟨hq0, by nlinarith, by rw [hq]; simp, ?_⟩
  intro d hd hqd' hmod
  obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hmod
  have he2 : e ≥ 2 := by
    rcases Nat.lt_or_ge e 2 with h | h
    · interval_cases e <;> simp at he <;> omega
    · exact h
  have hle := Nat.minFac_le_of_dvd (n := n) he2 (Dvd.intro_left d he.symm)
  nlinarith [Nat.mul_le_mul_left d hle, Nat.mul_lt_mul_of_pos_right hqd' hpos]

/-- the largest prime factor of `n > 1`, from its prime factorization (`Nat.primeFactorsList`: about √n steps) -/
theorem maxPrimeFactor_spec (n : Nat) (hn : n > 1) :
    Nat.Prime ((Nat.primeFactorsList n).foldl max 0) ∧ (Nat.primeFactorsList n).foldl max 0 ∣ n ∧
      ∀ q, Nat.Prime q → q ∣ n → q ≤ (Nat.primeFactorsList n).foldl max 0 := by
  have hne : Nat.primeFactorsList n ≠ [] := by
    intro h
    rw [Nat.primeFactorsList_eq_nil] at h
    omega
  have key : ∀ (l : List Nat) (b : Nat), (l.foldl max b = b ∨ l.foldl max b ∈ l) ∧ b ≤ l.foldl max b ∧
      ∀ x ∈ l, x ≤ l.foldl max b := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons y r ih =>
      intro b
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      obtain ⟨h1, h2, h3⟩ := ih (max b y)
      refine ⟨?_, by omega, by omega, h3⟩
      rcases h1 with h1 | h1
      · rw [h1]; rcases Nat.le_total b y with hb | hb
        · right; left; omega
        · left; omega
      · right; right; exact h1
  obtain ⟨h1, _, h3⟩ := key (Nat.primeFactorsList n) 0
  have hmem : (Nat.primeFactorsList n).foldl max 0 ∈ Nat.primeFactorsList n := by
    rcases h1 with h1 | h1
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have := h3 x hx
      have := (Nat.prime_of_mem_primeFactorsList hx).two_le
      omega
    · exact h1
  refine ⟨Nat.prime_of_mem_primeFactorsList hmem, Nat.dvd_of_mem_primeFactorsList hmem, ?_⟩
  intro q hq hqn
  exact h3 q ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hqn⟩)

/-- `a` is a product of three primes iff its prime factorization has three entries -/
theorem three_primes_iff (a : Nat) :
    (∃ p, p < a + 1 ∧ ∃ q, q < a + 1 ∧ ∃ r, r < a + 1 ∧ p * q * r = a ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r) ↔
      (Nat.primeFactorsList a).length = 3 := by
  constructor
  · rintro ⟨p, _, q, _, r, _, rfl, hp, hq, hr⟩
    have hperm := Nat.primeFactorsList_unique (n := p * q * r) (l := [p, q, r]) (by simp [Nat.mul_assoc])
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    rw [← hperm.length_eq]; rfl
  · intro h
    match hl : Nat.primeFactorsList a, h with
    | [p, q, r], _ =>
      have ha : a ≠ 0 := by intro h0; rw [h0, Nat.primeFactorsList_zero] at hl; simp at hl
      have hprod := Nat.prod_primeFactorsList ha
      rw [hl] at hprod
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at hprod
      have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have hr := Nat.prime_of_mem_primeFactorsList (show r ∈ Nat.primeFactorsList a by rw [hl]; simp)
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      have h1 := Nat.mul_le_mul_left p (Nat.mul_le_mul hq.two_le hr.two_le)
      have h2 := Nat.mul_le_mul_right (q * r) hp.two_le
      have h3 := Nat.mul_le_mul_left q hr.two_le
      have h4 := Nat.mul_le_mul_right r hq.two_le
      refine ⟨p, by omega, q, by omega, r, by omega, by rw [← hprod]; ring, hp, hq, hr⟩

/-- `b ^ e % m` by repeated squaring: about log e steps -/
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1 % m else
    let h := powMod b (e / 2) m
    if e % 2 = 0 then h * h % m else h * h % m * b % m
termination_by e
decreasing_by omega

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [powMod]
    split
    · subst_vars; simp
    · have h := ih (e / 2) (by omega)
      simp only [h]
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · rw [if_pos he, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
      · rw [if_neg (by omega), ← Nat.mul_mod, ← pow_add, Nat.mod_mul_mod, ← pow_succ,
          show e / 2 + e / 2 + 1 = e by omega]

end Refine

#eval Refine.powMod 2 1000000000 1000003
#eval decide (Nat.Prime 1000000007)
#eval (Nat.primeFactorsList 999999999).foldl max 0

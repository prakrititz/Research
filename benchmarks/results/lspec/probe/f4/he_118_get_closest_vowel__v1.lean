theorem find_reverse_range'_cases (p : ℕ → Bool) (a n : ℕ) :
    ((List.range' a n).reverse.find? p = none ∧ ∀ i, a ≤ i → i < a + n → p i = false) ∨
    ∃ b, (List.range' a n).reverse.find? p = some b ∧ a ≤ b ∧ b < a + n ∧ p b = true ∧
      ∀ j, b < j → j < a + n → p j = false := by
  induction n with
  | zero => left; exact ⟨by simp, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases hp : p (a + 1 * n) with
    | true => right; exact ⟨a + 1 * n, by simp [List.find?_cons, hp], by omega, by omega, hp, fun j h1 h2 => by omega⟩
    | false =>
      have hf : (a + 1 * n :: (List.range' a n).reverse).find? p = (List.range' a n).reverse.find? p := by
        simp [List.find?_cons, hp]
      rw [hf]
      rcases ih with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
      · left
        refine ⟨h1, fun i hi1 hi2 => ?_⟩
        by_cases hi : i < a + n
        · exact h2 i hi1 hi
        · have : i = a + 1 * n := by omega
          subst this; exact hp
      · right
        refine ⟨b, h1, h2, by omega, h4, fun j hj1 hj2 => ?_⟩
        by_cases hj : j < a + n
        · exact h5 j hj1 hj
        · have : j = a + 1 * n := by omega
          subst this; exact hp

theorem find_reverse_range_cases (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).reverse.find? p = none ∧ ∀ i, i < n → p i = false) ∨
    ∃ b, (List.range n).reverse.find? p = some b ∧ b < n ∧ p b = true ∧ ∀ j, b < j → j < n → p j = false := by
  rw [List.range_eq_range']
  rcases find_reverse_range'_cases p 0 n with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, fun i hi => h2 i (Nat.zero_le _) (by omega)⟩
  · exact Or.inr ⟨b, h1, by omega, h4, fun j hj1 hj2 => h5 j hj1 (by omega)⟩

theorem probe (word : String) (h_precond : getClosestVowel_precond word) :
    getClosestVowel_postcond word (let w := word.toList; let idx := (List.range' 1 (w.length - 2)).reverse.find? (fun i => decide (goodAt w i)); if idx ≠ none then String.singleton w[idx.getD 0]! else "") h_precond := by
  have hne : ∀ c : Char, String.singleton c ≠ "" := fun c h => by have := congrArg String.length h; simp at this
  rcases find_reverse_range'_cases (fun i => decide (goodAt word.toList i)) 1 (word.toList.length - 2) with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · simp only [getClosestVowel_postcond, h1, ne_eq, not_true_eq_false, if_false]
    refine ⟨⟨fun _ i hi hg => ?_, fun _ => rfl⟩, fun h => absurd rfl h⟩
    have e1 := hg.1; have e2 := hg.2.1
    have := h2 i e1 (by omega)
    simp [hg] at this
  · simp only [getClosestVowel_postcond, h1, ne_eq, reduceCtorEq, not_false_eq_true, if_true, Option.getD_some]
    refine ⟨⟨fun h => absurd h (hne _), fun h => ?_⟩, fun _ => ⟨b, by omega, by simpa using h4, rfl, fun j hj hbj hg => ?_⟩⟩
    · have := h4; simp only [decide_eq_true_eq] at this
      exact absurd this (h b (by omega))
    · have e2 := hg.2.1
      have := h5 j hbj (by omega)
      simp [hg] at this

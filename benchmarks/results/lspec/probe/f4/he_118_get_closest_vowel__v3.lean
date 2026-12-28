theorem find_reverse_range'_cases (p : ℕ → Bool) (a n : ℕ) :
    ((List.range' a n).reverse.find? p = none ∧ ∀ i, a ≤ i → i < a + n → p i = false) ∨
    ∃ b, (List.range' a n).reverse.find? p = some b ∧ a ≤ b ∧ b < a + n ∧ p b = true ∧
      ∀ j, b < j → j < a + n → p j = false := by
  induction n with
  | zero => left; exact ⟨by simp, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [List.range'_concat, Nat.one_mul, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    cases hp : p (a + n) with
    | true => exact Or.inr ⟨a + n, rfl, by omega, by omega, hp, fun j h1 h2 => by omega⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
      · refine Or.inl ⟨h1, fun i hi1 hi2 => ?_⟩
        by_cases hi : i < a + n
        · exact h2 i hi1 hi
        · have : i = a + n := by omega
          subst this; exact hp
      · refine Or.inr ⟨b, h1, h2, by omega, h4, fun j hj1 hj2 => ?_⟩
        by_cases hj : j < a + n
        · exact h5 j hj1 hj
        · have : j = a + n := by omega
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
  rcases find_reverse_range'_cases (fun i => decide (goodAt word.toList i)) 1 (word.toList.length - 2) with ⟨_h1, _h2⟩ | ⟨_b, _h1, _h2, _h3, _h4, _h5⟩
  · unfold getClosestVowel_postcond; dsimp only; rw [_h1]
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at _h2
    simp only [ne_eq, not_true_eq_false, if_false, true_iff, not_true, IsEmpty.forall_iff, and_true]
    intro i hi hg
    exact _h2 i hg.1 (by have := hg.2.1; omega) hg
  · unfold getClosestVowel_postcond; dsimp only; rw [_h1]
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at _h4 _h5
    have _hne : ∀ c : Char, String.singleton c ≠ "" := fun c h => by have := congrArg String.length h; simp at this
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true, Option.getD_some]
    refine ⟨⟨fun h => absurd h (_hne _), fun h => absurd _h4 (h _b (by omega))⟩, fun _ => ⟨_b, by omega, _h4, rfl, fun j hj hbj hg => _h5 j hbj (by have := hg.2.1; omega) hg⟩⟩

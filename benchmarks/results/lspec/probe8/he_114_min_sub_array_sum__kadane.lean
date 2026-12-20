-- GPT-5.4 (he8_1221) on he_114: Kadane (minimum version). Invariant: curr is the least sum of a slice ending at i,
-- best the least over all slices of the prefix. Step: curr' = min(l[i], curr + l[i]), best' = min(best, curr').

/-- extending a slice that ends at i by l[i] -/
theorem slice_sum_succ (l : List ℤ) (s i : ℕ) (hs : s ≤ i) (hi : i < l.length) :
    ((l.drop s).take (i + 1 - s)).sum = ((l.drop s).take (i - s)).sum + l[i]! := by
  have hlen : i - s < (l.drop s).length := by rw [List.length_drop]; omega
  have e : i + 1 - s = i - s + 1 := by omega
  rw [e, Refine.take_succ_bang (l.drop s) (i - s) hlen, List.sum_append, List.sum_singleton]
  congr 1
  have h1 : i - s < (l.drop s).length := hlen
  rw [getElem!_pos (l.drop s) (i - s) h1, getElem!_pos l i hi, List.getElem_drop]
  congr 1; omega

theorem kadane_min_step (l : List ℤ) (i : ℕ) (curr best : ℤ) (hi : i < l.length)
    (hc1 : ∃ s, s < i ∧ ((l.drop s).take (i - s)).sum = curr)
    (hc2 : ∀ s, s < i → curr ≤ ((l.drop s).take (i - s)).sum)
    (hb1 : ∃ j, j ≤ i ∧ ∃ s, s < j ∧ ((l.drop s).take (j - s)).sum = best)
    (hb2 : ∀ j, j ≤ i → ∀ s, s < j → best ≤ ((l.drop s).take (j - s)).sum) :
    (∃ s, s < i + 1 ∧ ((l.drop s).take (i + 1 - s)).sum = min l[i]! (curr + l[i]!)) ∧
    (∀ s, s < i + 1 → min l[i]! (curr + l[i]!) ≤ ((l.drop s).take (i + 1 - s)).sum) ∧
    (∃ j, j ≤ i + 1 ∧ ∃ s, s < j ∧ ((l.drop s).take (j - s)).sum = min best (min l[i]! (curr + l[i]!))) ∧
    (∀ j, j ≤ i + 1 → ∀ s, s < j → min best (min l[i]! (curr + l[i]!)) ≤ ((l.drop s).take (j - s)).sum) := by
  have hself : ((l.drop i).take (i + 1 - i)).sum = l[i]! := by
    rw [slice_sum_succ l i i le_rfl hi]; simp
  have hc1' : ∃ s, s < i + 1 ∧ ((l.drop s).take (i + 1 - s)).sum = min l[i]! (curr + l[i]!) := by
    rcases le_total l[i]! (curr + l[i]!) with h | h
    · exact ⟨i, by omega, by rw [hself, min_eq_left h]⟩
    · obtain ⟨s, hs, hsum⟩ := hc1
      exact ⟨s, by omega, by rw [slice_sum_succ l s i (by omega) hi, hsum, min_eq_right h]⟩
  have hc2' : ∀ s, s < i + 1 → min l[i]! (curr + l[i]!) ≤ ((l.drop s).take (i + 1 - s)).sum := by
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
    · rw [slice_sum_succ l s i (by omega) hi]
      exact le_trans (min_le_right _ _) (by linarith [hc2 s hs])
    · subst hs; rw [hself]; exact min_le_left _ _
  refine ⟨hc1', hc2', ?_, ?_⟩
  · rcases le_total best (min l[i]! (curr + l[i]!)) with h | h
    · obtain ⟨j, hj, s, hs, hsum⟩ := hb1
      exact ⟨j, by omega, s, hs, by rw [hsum, min_eq_left h]⟩
    · obtain ⟨s, hs, hsum⟩ := hc1'
      exact ⟨i + 1, le_rfl, s, hs, by rw [hsum, min_eq_right h]⟩
  · intro j hj s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj | hj
    · exact le_trans (min_le_left _ _) (hb2 j (by omega) s hs)
    · subst hj; exact le_trans (min_le_right _ _) (hc2' s hs)

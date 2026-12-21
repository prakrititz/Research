/-- a balanced list (by `o` and `c`) followed by another is balanced -/
theorem bal_append {α : Type} [DecidableEq α] (o c : α) (a b : List α)
    (ha : (∀ j, j ≤ a.length → (a.take j).count c ≤ (a.take j).count o) ∧ a.count o = a.count c)
    (hb : (∀ j, j ≤ b.length → (b.take j).count c ≤ (b.take j).count o) ∧ b.count o = b.count c) :
    (∀ j, j ≤ (a ++ b).length → ((a ++ b).take j).count c ≤ ((a ++ b).take j).count o) ∧
      (a ++ b).count o = (a ++ b).count c := by
  refine ⟨fun j hj => ?_, by simp only [List.count_append]; omega⟩
  by_cases hja : j ≤ a.length
  · rw [List.take_append_of_le_length hja]; exact ha.1 j hja
  · rw [List.take_append, List.take_of_length_le (by omega), List.count_append, List.count_append]
    have := hb.1 (j - a.length) (by simp at hj; omega)
    omega

/-- the open group `cur` extended by one element still has no balanced proper non-empty prefix, and `cur` itself
(when not empty) is not balanced -/
theorem min_extend {α : Type} [DecidableEq α] (o c : α) (cur : List α) (x : α)
    (h6 : cur = [] ∨ (¬ ((∀ j, j ≤ cur.length → (cur.take j).count c ≤ (cur.take j).count o) ∧ cur.count o = cur.count c) ∧
      ∀ k, k < cur.length → 0 < k →
        ¬ ((∀ j, j ≤ (cur.take k).length → ((cur.take k).take j).count c ≤ ((cur.take k).take j).count o) ∧
          (cur.take k).count o = (cur.take k).count c))) :
    ∀ k, k < (cur ++ [x]).length → 0 < k →
      ¬ ((∀ j, j ≤ ((cur ++ [x]).take k).length → (((cur ++ [x]).take k).take j).count c ≤ (((cur ++ [x]).take k).take j).count o) ∧
        ((cur ++ [x]).take k).count o = ((cur ++ [x]).take k).count c) := by
  intro k hk hk0
  simp only [List.length_append, List.length_singleton] at hk
  have hkl : k ≤ cur.length := by omega
  rw [List.take_append_of_le_length hkl]
  rcases h6 with h | ⟨hnb, hmin⟩
  · subst h; simp at hkl; omega
  · rcases Nat.lt_or_ge k cur.length with h | h
    · exact hmin k h hk0
    · have : k = cur.length := by omega
      subst this; rw [List.take_length]; exact hnb

/-- the open group keeps "never more `c` than `o` in a prefix" when the next element is added, if the whole input
`F` is balanced and the closed groups before it are -/
theorem prefix_extend {α : Type} [DecidableEq α] (o c : α) (F pre cur : List α) (x : α) (i : ℕ)
    (hF : ∀ j, j ≤ F.length → (F.take j).count c ≤ (F.take j).count o) (hi : i < F.length)
    (heq : pre ++ (cur ++ [x]) = F.take (i + 1)) (hpre : pre.count o = pre.count c)
    (h5 : ∀ k, k ≤ cur.length → (cur.take k).count c ≤ (cur.take k).count o) :
    ∀ k, k ≤ (cur ++ [x]).length → ((cur ++ [x]).take k).count c ≤ ((cur ++ [x]).take k).count o := by
  intro k hk
  by_cases hkl : k ≤ cur.length
  · rw [List.take_append_of_le_length hkl]; exact h5 k hkl
  · have : k = (cur ++ [x]).length := by simp at hk ⊢; omega
    subst this
    rw [List.take_length]
    have h := hF (i + 1) (by omega)
    rw [← heq] at h
    simp only [List.count_append] at h ⊢
    omega

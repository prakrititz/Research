theorem allsame_exit {α : Type} [Inhabited α] [DecidableEq α] (l : List α) (ok : Bool) (i : Nat) (hi : i ≤ l.length) (hg : ¬ i < l.length)
    (h : ok = true ↔ ∀ k, k < i → l[k]! = l[0]!) :
    (ok = true → List.Pairwise (· = ·) l) ∧ (¬ ok = true → l ≠ [] ∧ l.any (fun x => decide (x ≠ l[0]!)) = true) := by
  have hn : i = l.length := by omega
  subst hn
  refine ⟨fun h' => Refine.pairwise_eq_of_all_eq_head _ (h.mp h'), fun h' => ?_⟩
  have hn : ¬ ∀ k, k < l.length → l[k]! = l[0]! := fun h'' => h' (h.mpr h'')
  push_neg at hn
  obtain ⟨k, hk, hne⟩ := hn
  refine ⟨fun h0 => by simp [h0] at hk, ?_⟩
  rw [List.any_eq_true]
  exact ⟨l[k]!, by rw [getElem!_pos _ k hk]; exact List.getElem_mem hk, by simpa using hne⟩
theorem probe (s : String) (i : Nat) (ok : Bool) (h_precond : allCharactersSame_precond s) (h1i : ((i ≤ s.toList.length) ∧ ((ok = true) ↔ (∀ k, (k < i) → (s.toList[k]! = s.toList[0]!))))) (h1g : ¬ (i < s.toList.length)) :
    allCharactersSame_postcond s (ok) h_precond := by
  (try unfold allCharactersSame_postcond allCharactersSame_precond at *); (try casesm* _ ∧ _); exact allsame_exit _ _ _ ‹_› ‹_› ‹_›

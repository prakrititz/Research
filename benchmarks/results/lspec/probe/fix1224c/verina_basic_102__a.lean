theorem ts_outer_exit (nums : Array Int) (target : Int) (hp : ¬ List.Pairwise (fun a b => a + b ≠ target) nums.toList)
    (i a b : Nat) (found : Bool)
    (hinv : i ≤ nums.size ∧ (found = true → a < b ∧ b < nums.size ∧ nums[a]! + nums[b]! = target ∧
      (∀ i' j', i' < a → i' < j' → j' < nums.size → nums[i']! + nums[j']! ≠ target) ∧
      ∀ j', a < j' → j' < b → nums[a]! + nums[j']! ≠ target) ∧
      (found = false → ∀ i' j', i' < i → i' < j' → j' < nums.size → nums[i']! + nums[j']! ≠ target))
    (hn : ¬ (i < nums.size ∧ found = false)) :
    a < b ∧ b < nums.size ∧ nums[a]! + nums[b]! = target ∧
    ((nums.toList.take a).zipIdx.all (fun ⟨x, i'⟩ => (nums.toList.drop (i' + 1)).all (fun y => x + y ≠ target))) = true ∧
    (((nums.toList.drop (a + 1)).take (b - a - 1)).all (fun y => nums[a]! + y ≠ target)) = true := by
  obtain ⟨hi, hf1, hf2⟩ := hinv
  by_cases hf : found = true
  · obtain ⟨hab, hb, hs, h1, h2⟩ := hf1 hf
    have hb' : b < nums.toList.length := by simpa using hb
    have hab' : a < nums.size := by omega
    obtain ⟨l1, l2⟩ := Refine.ts_lex_all nums.toList target a b hb'
      (fun i' j' hi' hij hj => by
        have hj' : j' < nums.size := by simpa using hj
        rw [Refine.toList_getElem_bang nums i' (by omega), Refine.toList_getElem_bang nums j' hj']
        exact h1 i' j' hi' hij hj')
      (fun j' ha hjb => by
        rw [Refine.toList_getElem_bang nums a hab', Refine.toList_getElem_bang nums j' (by omega)]
        exact h2 j' ha hjb)
    rw [Refine.toList_getElem_bang nums a hab'] at l2
    exact ⟨hab, hb, hs, l1, l2⟩
  · exfalso
    have hff : found = false := by simpa using hf
    have hin : i = nums.size := by
      by_contra hne
      exact hn ⟨by omega, hff⟩
    apply hp
    exact Refine.ts_pairwise_none nums.toList target (fun i' j' hij hj => by
      have hj' : j' < nums.size := by simpa using hj
      rw [Refine.toList_getElem_bang nums i' (by omega), Refine.toList_getElem_bang nums j' hj']
      exact hf2 hff i' j' (by omega) hij hj')
theorem probe (nums : Array Int) (target : Int) (i : Nat) (a : Nat) (b : Nat) (found : Bool) (h_precond : twoSum_precond nums target) (h1i : ((i ≤ nums.size) ∧ (((found = true) → ((a < b) ∧ ((b < nums.size) ∧ (((nums[a]! + nums[b]!) = target) ∧ ((∀ i' j', (i' < a) → ((i' < j') → ((j' < nums.size) → ((nums[i']! + nums[j']!) ≠ target)))) ∧ (∀ j', (a < j') → ((j' < b) → ((nums[a]! + nums[j']!) ≠ target)))))))) ∧ ((found = false) → (∀ i' j', (i' < i) → ((i' < j') → ((j' < nums.size) → ((nums[i']! + nums[j']!) ≠ target)))))))) (h1g : ¬ ((i < nums.size) ∧ (found = false))) :
    twoSum_postcond nums target ((a, b)) h_precond := by
  (try unfold twoSum_postcond at *); (try unfold twoSum_precond at h_precond)
  exact ts_outer_exit _ _ h_precond.2 _ _ _ _ h1i h1g

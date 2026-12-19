theorem mem_pairs_lt (n i j : Nat) :
    (i, j) ∈ (List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d))) ↔
      i < j ∧ j < n := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, d, hd, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨i, by omega, j - i - 1, by omega, rfl, by omega⟩

theorem pairs_lt_sorted (n : Nat) :
    ((List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d)))).Pairwise
      (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl, by omega⟩)
  · exact List.pairwise_lt_range.imp (fun {a b} h x hx y hy => by
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨d, _, rfl⟩ := hx
      obtain ⟨e, _, rfl⟩ := hy
      exact Or.inl h)

theorem find_pairs_first (n : Nat) (q : Nat × Nat → Bool) (i j : Nat)
    (h : ((List.range n).flatMap (fun i => (List.range ((n - i) - 1)).map (fun d => (i, (i + 1) + d)))).find? q
      = some (i, j)) :
    i < j ∧ j < n ∧ q (i, j) = true ∧
      (∀ i' j', i' < j' → j' < n → (i' < i ∨ (i' = i ∧ j' < j)) → q (i', j') = false) := by
  have hm := List.mem_of_find?_eq_some h
  rw [mem_pairs_lt] at hm
  obtain ⟨hq, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨hm.1, hm.2, hq, ?_⟩
  intro i' j' h1 h2 hlt
  have hmem := (mem_pairs_lt n i' j').mpr ⟨h1, h2⟩
  have hs := pairs_lt_sorted n
  rw [heq] at hmem hs
  rcases List.mem_append.mp hmem with ha | hb
  · simpa using has _ ha
  · exfalso
    rcases List.mem_cons.mp hb with he | hbs
    · simp only [Prod.mk.injEq] at he; omega
    · have hr := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hbs
      simp only at hr; omega

theorem probe (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (((List.range nums.length).flatMap (fun i => (List.range ((nums.length - i) - 1)).map (fun d => (i, (i + 1) + d)))).find? (fun p => (nums[p.1]! + nums[p.2]!) = target)) h_precond := by
  unfold twoSum_postcond
  generalize hf : List.find? _ _ = o
  cases o with
  | none =>
    rw [List.find?_eq_none] at hf
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := hf (i, j) ((mem_pairs_lt _ _ _).mpr ⟨hij, hj⟩)
    simp only [decide_eq_true_eq] at this
    rwa [getElem!_pos nums i hi, getElem!_pos nums j hj] at this
  | some q =>
    obtain ⟨i, j⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := find_pairs_first _ _ _ _ hf
    dsimp only
    refine ⟨h1, h2, by simpa using h3, ?_, ?_⟩
    · apply Refine.zipIdx_take_all_drop nums i (fun a b => decide (a + b ≠ target))
      intro i' j' a b c
      have := h4 i' j' b c (Or.inl a)
      simpa using this
    · apply Refine.drop_take_all
      intro k a b c
      have := h4 i k a c (Or.inr ⟨rfl, b⟩)
      simpa using this

set_option maxHeartbeats 200000 in
theorem probe (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (((List.range nums.length).flatMap (fun i => (List.range ((nums.length - i) - 1)).map (fun d => (i, (i + 1) + d)))).find? (fun p => (nums[p.1]! + nums[p.2]!) = target)) h_precond := by
  unfold twoSum_postcond
  generalize _hf : List.find? _ _ = _o
  cases _o with
  | none =>
    rw [List.find?_eq_none] at _hf
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := _hf (i, j) ((Refine.mem_pairs_lt _ _ _).mpr ⟨hij, hj⟩)
    simp only [decide_eq_true_eq, beq_iff_eq] at this
    rwa [getElem!_pos nums i hi, getElem!_pos nums j hj] at this
  | some _q =>
    obtain ⟨i, j⟩ := _q
    obtain ⟨h1, h2, h3, h4⟩ := Refine.find_pairs_first _ _ _ _ _hf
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

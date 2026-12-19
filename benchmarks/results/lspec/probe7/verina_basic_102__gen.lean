set_option maxHeartbeats 200000 in
theorem probe (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (let i := ((List.range nums.size).find? (fun i => ∃ k, (k < ((nums.size - i) - 1)) ∧ ((nums[i]! + nums[(i + 1) + k]!) = target))).getD 0; let k := ((List.range ((nums.size - i) - 1)).find? (fun k => (nums[i]! + nums[(i + 1) + k]!) = target)).getD 0; (i, (i + 1) + k)) h_precond := by
  have _hpair : ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
    unfold twoSum_precond at h_precond
    obtain ⟨_, _hp⟩ := h_precond
    rw [List.pairwise_iff_getElem] at _hp
    push_neg at _hp
    obtain ⟨_i, _j, _hi, _hj, _hij, _hs⟩ := _hp
    simp only [Array.length_toList] at _hi _hj
    refine ⟨_i, _j, _hij, _hj, ?_⟩
    rw [getElem!_pos nums _i _hi, getElem!_pos nums _j _hj]; simpa using _hs
  obtain ⟨_i0, _j0, _h01, _h0n, _h0s⟩ := _hpair
  unfold twoSum_postcond
  dsimp only
  find_range_facts
  obtain ⟨_o1, _o2, _o3⟩ := hfind0 ⟨_i0, by omega, by
    simp only [decide_eq_true_eq]
    first
    | exact ⟨_j0 - _i0 - 1, by omega, by rw [show _i0 + 1 + (_j0 - _i0 - 1) = _j0 by omega]; exact _h0s⟩
    | exact ⟨_j0, by omega, _h0s⟩⟩
  generalize ((List.range nums.size).find? _).getD _ = _I at *
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and] at _o1 _o2
  obtain ⟨_k1, _k2, _k3⟩ := hfind1 (by simpa using _o1)
  generalize ((List.range _).find? _).getD _ = _K at *
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at _k1 _k2
  have _hbang : ∀ x, x < nums.size → nums.toList[x]! = nums[x]! := by
    intro x hx; rw [getElem!_pos nums.toList x (by simpa using hx), getElem!_pos nums x hx]; simp
  refine ⟨by omega, by omega, _k1, ?_, ?_⟩
  · apply Refine.zipIdx_take_all_drop nums.toList _I (fun a b => decide (a + b ≠ target))
    intro i' j a b c
    simp only [Array.length_toList] at c
    rw [_hbang i' (by omega), _hbang j c]
    simp only [ne_eq, decide_eq_true_eq]
    have := _o2 i' a (j - i' - 1) (by omega)
    rwa [show i' + 1 + (j - i' - 1) = j by omega] at this
  · apply Refine.drop_take_all
    intro k a b c
    simp only [Array.length_toList] at c
    rw [_hbang k c]
    simp only [ne_eq, decide_eq_true_eq]
    have := _k2 (k - _I - 1) (by omega)
    rwa [show _I + 1 + (k - _I - 1) = k by omega] at this

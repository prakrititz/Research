theorem pfA (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
  (try unfold twoSum_precond at h_precond); (try dsimp only at h_precond)
  obtain ⟨_, _ha, _⟩ := h_precond
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq, beq_iff_eq] at _ha
  trace_state
  first | grind | aesop

theorem pfB (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
  (try unfold twoSum_precond at h_precond); (try dsimp only at h_precond)
  obtain ⟨_, _ha, _⟩ := h_precond
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq, beq_iff_eq] at _ha
  first | grind [add_comm] | (obtain ⟨_x, _hx, _y, _hy, _hs⟩ := _ha; exact ⟨_y, _x, _hy, _hx, by linarith⟩)

theorem hitC (nums : Array Int) (target : Int) (_q : ℕ × ℕ)
    (_hm : _q.2 < nums.size ∧ _q.1 < _q.2 ∧ nums[_q.2]! + nums[_q.1]! = target) :
    ([_q.1, _q.2].toArray).size = 2 ∧ [_q.1, _q.2].toArray[0]! < nums.size ∧ [_q.1, _q.2].toArray[1]! < nums.size ∧
      [_q.1, _q.2].toArray[0]! < [_q.1, _q.2].toArray[1]! ∧ nums[[_q.1, _q.2].toArray[0]!]! + nums[[_q.1, _q.2].toArray[1]!]! = target := by
  (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> first | omega | linarith | (simp; omega) | (simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]; linarith) | (simp -discharger; linarith) | (simp_all; linarith) | (simp_all [add_comm])

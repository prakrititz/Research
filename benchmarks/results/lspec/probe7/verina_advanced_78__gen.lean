set_option maxHeartbeats 200000 in
theorem probe (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target ((((List.range nums.length).flatMap (fun j => (List.range j).map (fun i => (i, j)))).find? (fun p => nums[p.1]! + nums[p.2]! == target)).getD (0, 1)) h_precond := by
  have _pair : ∃ i j, i < j ∧ j < nums.length ∧ nums[i]! + nums[j]! = target := by
    (try unfold twoSum_precond at h_precond); (try dsimp only at h_precond)
    first
    | (obtain ⟨_, _hc⟩ := h_precond; have _hpos := Nat.lt_of_lt_of_eq Nat.zero_lt_one _hc.symm
       rw [List.count_pos_iff] at _hpos
       simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq] at _hpos; first | grind | grind [add_comm] | aesop)
    | (obtain ⟨_, _ha, _⟩ := h_precond; simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq] at _ha
       first | (obtain ⟨_x, _hx, _y, _hy, _hs⟩ := _ha; first | exact ⟨_y, _x, by omega, by omega, by linarith⟩ | exact ⟨_x, _y, by omega, by omega, by linarith⟩) | grind [add_comm] | aesop)
    | (simp_all [List.any_eq_true]; first | grind [add_comm] | aesop)
  obtain ⟨_i, _j, _hij, _hj, _hs⟩ := _pair
  (try unfold twoSum_postcond at *); (try dsimp only at ⊢)
  generalize _hq : List.find? _ _ = _o at *
  cases _o with
  | none =>
    exfalso
    rw [List.find?_eq_none] at _hq
    first
    | exact absurd (by first | simpa using _hs | (simp only [beq_iff_eq, decide_eq_true_eq]; grind)) (_hq (_i, _j) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind))
    | exact absurd (by first | simpa using _hs | (simp only [beq_iff_eq, decide_eq_true_eq]; grind)) (_hq (_j, _i) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind))
  | some _q =>
    have _hm := List.mem_of_find?_eq_some _hq
    have _hp := List.find?_some _hq
    simp only [Option.getD_some] at *
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff] at _hm
    simp only [beq_iff_eq, decide_eq_true_eq] at _hp
    (try casesm* _ ∧ _)
    (repeat' apply And.intro) <;> first | omega | linarith | (simp; omega) | (simp -discharger; linarith) | simpa using _hp | (simp_all; omega) | (simp_all; simp only [← getElem!_pos] at *; linarith) | (simp_all; linarith) | simp_all | grind [add_comm, getElem!_pos]

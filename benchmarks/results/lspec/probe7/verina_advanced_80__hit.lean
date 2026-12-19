set_option maxHeartbeats 200000 in
theorem probe1 (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (let p := ((List.range nums.size).flatMap (fun i => ((List.range i).filter (fun j => (nums[i]! + nums[j]!) = target)).map (fun j => (j, i)))).headD (0, 1); [p.1, p.2].toArray) h_precond := by
  have _pair : ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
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
  generalize _hL : List.flatMap _ _ = _L
  cases _L with
  | nil =>
    exfalso
    rw [List.eq_nil_iff_forall_not_mem] at _hL
    first | exact _hL (_i, _j) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind) | exact _hL (_j, _i) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind)
  | cons _q _t =>
    have _hm := List.mem_cons_self (a := _q) (l := _t)
    rw [← _hL] at _hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff] at _hm
    have _hp := True.intro
    simp only [List.headD_cons]
    (try casesm* _ ∧ _)
    (repeat' apply And.intro) <;> first | omega | linarith | (simp -discharger; linarith) | (simp_all; simp only [← getElem!_pos] at *; linarith) | (simp_all; linarith) | grind [add_comm, getElem!_pos]

set_option maxHeartbeats 200000 in
theorem probe2 (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (let p := ((List.range nums.size).flatMap (fun i => ((List.range i).filter (fun j => (nums[i]! + nums[j]!) = target)).map (fun j => (j, i)))).headD (0, 1); [p.1, p.2].toArray) h_precond := by
  have _pair : ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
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
  generalize _hL : List.flatMap _ _ = _L
  cases _L with
  | nil =>
    exfalso
    rw [List.eq_nil_iff_forall_not_mem] at _hL
    first | exact _hL (_i, _j) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind) | exact _hL (_j, _i) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind)
  | cons _q _t =>
    have _hm := List.mem_cons_self (a := _q) (l := _t)
    rw [← _hL] at _hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff] at _hm
    have _hp := True.intro
    simp only [List.headD_cons]
    simp only [exists_eq_right, exists_eq_right_right, exists_and_right, exists_eq_left, exists_prop, and_assoc] at _hm
    (try casesm* _ ∧ _)
    (repeat' apply And.intro) <;> first | omega | linarith | (simp -discharger; linarith) | (simp_all; simp only [← getElem!_pos] at *; linarith) | grind [add_comm]

set_option maxHeartbeats 200000 in
theorem probe3 (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (let p := ((List.range nums.size).flatMap (fun i => ((List.range i).filter (fun j => (nums[i]! + nums[j]!) = target)).map (fun j => (j, i)))).headD (0, 1); [p.1, p.2].toArray) h_precond := by
  have _pair : ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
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
  generalize _hL : List.flatMap _ _ = _L
  cases _L with
  | nil =>
    exfalso
    rw [List.eq_nil_iff_forall_not_mem] at _hL
    first | exact _hL (_i, _j) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind) | exact _hL (_j, _i) (by simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq]; grind)
  | cons _q _t =>
    have _hm := List.mem_cons_self (a := _q) (l := _t)
    rw [← _hL] at _hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', Refine.mem_drop_bang, decide_eq_true_eq, beq_iff_eq, Prod.ext_iff] at _hm
    have _hp := True.intro
    simp only [List.headD_cons]
    simp_all
    (repeat' apply And.intro) <;> first | omega | linarith | (simp only [← getElem!_pos] at *; linarith) | (simp only [← getElem!_pos] at *; simp only [add_comm] at *; omega) | grind [add_comm]

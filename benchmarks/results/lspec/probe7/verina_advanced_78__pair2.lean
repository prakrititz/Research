theorem tw_find_getD {α : Type} (l : List α) (p : α → Bool) (d : α) (h : ∃ x ∈ l, p x = true) :
    (l.find? p).getD d ∈ l ∧ p ((l.find? p).getD d) = true := by
  cases hf : l.find? p with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨x, hx, hp⟩ := h
    exact absurd hp (by simpa using hf x hx)
  | some y => exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩

theorem tw_mem_drop {α : Type} [Inhabited α] (l : List α) (m : Nat) (y : α) :
    y ∈ l.drop m ↔ ∃ k, m ≤ k ∧ k < l.length ∧ l[k]! = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_drop] at hk
    exact ⟨m + k, by omega, by omega, by rw [getElem!_pos l (m + k) (by omega)]; simp [List.getElem_drop]⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k - m, by simp; omega, by rw [getElem!_pos l k h2]; simp [List.getElem_drop]; congr 1; omega⟩

-- piece 1: the pair fact from the precondition (count of pairwise sums = 1)
theorem pair78 (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    ∃ i j, i < j ∧ j < nums.length ∧ nums[i]! + nums[j]! = target := by
  (try unfold twoSum_precond at *); (try dsimp only at *)
  obtain ⟨_, _hc⟩ := h_precond
  have _hpos := Nat.lt_of_lt_of_eq Nat.zero_lt_one _hc.symm
  rw [List.count_pos_iff] at _hpos
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, tw_mem_drop] at _hpos
  first | grind | aesop | (simp_all; omega)

-- piece 2: the whole obligation (GPT-5.4's first reply), given the pair fact
theorem probeA (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target ((((List.range nums.length).flatMap (fun j => (List.range j).map (fun i => (i, j)))).find? (fun p => nums[p.1]! + nums[p.2]! == target)).getD (0, 1)) h_precond := by
  obtain ⟨_i, _j, _hij, _hj, _hs⟩ := pair78 nums target h_precond
  (try unfold twoSum_postcond at *); (try unfold twoSum_precond at *); (try dsimp only at *)
  generalize _hq : List.find? _ _ = _o at *
  cases _o with
  | none =>
    exfalso
    rw [List.find?_eq_none] at _hq
    first
    | exact absurd (by simpa using _hs) (_hq (_i, _j) (by simp; omega))
    | exact absurd (by simpa using _hs) (_hq (_j, _i) (by simp; omega))
  | some _q =>
    have _hm := List.mem_of_find?_eq_some _hq
    have _hp := List.find?_some _hq
    simp only [Option.getD_some] at *
    obtain ⟨_, _, _, _, rfl⟩ := _hm
    simp only [beq_iff_eq] at _hp
    (repeat' apply And.intro) <;> first | omega | simpa using _hp | simp_all | grind

-- piece 2: the whole obligation (GPT-5.4's first reply), given the pair fact
theorem probeB (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target ((((List.range nums.length).flatMap (fun j => (List.range j).map (fun i => (i, j)))).find? (fun p => nums[p.1]! + nums[p.2]! == target)).getD (0, 1)) h_precond := by
  obtain ⟨_i, _j, _hij, _hj, _hs⟩ := pair78 nums target h_precond
  (try unfold twoSum_postcond at *); (try unfold twoSum_precond at *); (try dsimp only at *)
  generalize _hq : List.find? _ _ = _o at *
  cases _o with
  | none =>
    exfalso
    rw [List.find?_eq_none] at _hq
    first
    | exact absurd (by simpa using _hs) (_hq (_i, _j) (by simp; omega))
    | exact absurd (by simpa using _hs) (_hq (_j, _i) (by simp; omega))
  | some _q =>
    have _hm := List.mem_of_find?_eq_some _hq
    have _hp := List.find?_some _hq
    simp only [Option.getD_some] at *
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', tw_mem_drop, Prod.ext_iff] at _hm
    simp only [beq_iff_eq] at _hp
    (repeat' apply And.intro) <;> first | omega | simpa using _hp | grind

-- piece 2: the whole obligation (GPT-5.4's first reply), given the pair fact
theorem probeC (nums : List Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target ((((List.range nums.length).flatMap (fun j => (List.range j).map (fun i => (i, j)))).find? (fun p => nums[p.1]! + nums[p.2]! == target)).getD (0, 1)) h_precond := by
  obtain ⟨_i, _j, _hij, _hj, _hs⟩ := pair78 nums target h_precond
  (try unfold twoSum_postcond at *); (try unfold twoSum_precond at *); (try dsimp only at *)
  generalize _hq : List.find? _ _ = _o at *
  cases _o with
  | none =>
    exfalso
    rw [List.find?_eq_none] at _hq
    first
    | exact absurd (by simpa using _hs) (_hq (_i, _j) (by simp; omega))
    | exact absurd (by simpa using _hs) (_hq (_j, _i) (by simp; omega))
  | some _q =>
    have _hm := List.mem_of_find?_eq_some _hq
    have _hp := List.find?_some _hq
    simp only [Option.getD_some] at *
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, List.mem_range', tw_mem_drop] at _hm
    obtain ⟨_, _, _, _, rfl⟩ := _hm
    simp only [beq_iff_eq] at _hp
    (repeat' apply And.intro) <;> first | omega | simpa using _hp | simp_all | grind


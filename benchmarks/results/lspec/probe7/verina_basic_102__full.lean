theorem zipIdx_take_all_drop {α : Type} [Inhabited α] (l : List α) (i : Nat) (R : α → α → Bool)
    (h : ∀ i' j, i' < i → i' < j → j < l.length → R l[i']! l[j]! = true) :
    ((l.take i).zipIdx.all (fun x => (l.drop (x.2 + 1)).all (fun b => R x.1 b))) = true := by
  rw [List.all_eq_true]
  rintro ⟨a, i'⟩ hm
  rw [List.mem_iff_getElem] at hm
  obtain ⟨n, hn, he⟩ := hm
  simp only [List.length_zipIdx, List.length_take] at hn
  simp only [List.getElem_zipIdx, List.getElem_take, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.all_eq_true]
  intro b hb
  rw [Refine.mem_drop_bang] at hb
  obtain ⟨k, h1, h2, rfl⟩ := hb
  have := h n k (by omega) (by omega) h2
  simpa [getElem!_pos l n (by omega)] using this

theorem drop_take_all {α : Type} [Inhabited α] (l : List α) (i j : Nat) (p : α → Bool)
    (h : ∀ k, i < k → k < j → k < l.length → p l[k]! = true) :
    ((l.drop (i + 1)).take (j - i - 1)).all p = true := by
  rw [List.all_eq_true]
  intro b hb
  have hb' := List.mem_of_mem_take hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨n, hn, rfl⟩ := hb
  simp only [List.length_take, List.length_drop] at hn
  have := h (i + 1 + n) (by omega) (by omega) (by omega)
  simpa [List.getElem_take, List.getElem_drop, getElem!_pos l (i + 1 + n) (by omega)] using this


theorem probe (nums : Array Int) (target : Int) (h_precond : twoSum_precond nums target) :
    twoSum_postcond nums target (let i := ((List.range nums.size).find? (fun i => ∃ k, (k < ((nums.size - i) - 1)) ∧ ((nums[i]! + nums[(i + 1) + k]!) = target))).getD 0; let k := ((List.range ((nums.size - i) - 1)).find? (fun k => (nums[i]! + nums[(i + 1) + k]!) = target)).getD 0; (i, (i + 1) + k)) h_precond := by
  have hpair : ∃ i j, i < j ∧ j < nums.size ∧ nums[i]! + nums[j]! = target := by
    unfold twoSum_precond at h_precond
    obtain ⟨_, hp⟩ := h_precond
    rw [List.pairwise_iff_getElem] at hp
    push_neg at hp
    obtain ⟨i, j, hi, hj, hij, hs⟩ := hp
    simp only [Array.length_toList] at hi hj
    refine ⟨i, j, hij, hj, ?_⟩
    rw [getElem!_pos nums i hi, getElem!_pos nums j hj]; simpa using hs
  obtain ⟨i0, j0, h01, h0n, h0s⟩ := hpair
  unfold twoSum_postcond
  dsimp only
  find_range_facts
  obtain ⟨o1, o2, o3⟩ := hfind0 ⟨i0, by omega, by
    simp only [decide_eq_true_eq]
    exact ⟨j0 - i0 - 1, by omega, by rw [show i0 + 1 + (j0 - i0 - 1) = j0 by omega]; exact h0s⟩⟩
  generalize ((List.range nums.size).find? _).getD 0 = I at *
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and] at o1 o2
  obtain ⟨k1, k2, k3⟩ := hfind1 (by simpa using o1)
  generalize ((List.range _).find? _).getD 0 = K at *
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at k1 k2
  have hbang : ∀ x, x < nums.size → nums.toList[x]! = nums[x]! := by
    intro x hx; rw [getElem!_pos nums.toList x (by simpa using hx), getElem!_pos nums x hx]; simp
  refine ⟨by omega, by omega, k1, ?_, ?_⟩
  · apply zipIdx_take_all_drop nums.toList I (fun a b => decide (a + b ≠ target))
    intro i' j a b c
    simp only [Array.length_toList] at c
    rw [hbang i' (by omega), hbang j c]
    simp only [ne_eq, decide_eq_true_eq]
    have := o2 i' a (j - i' - 1) (by omega)
    rwa [show i' + 1 + (j - i' - 1) = j by omega] at this
  · apply drop_take_all
    intro k a b c
    simp only [Array.length_toList] at c
    rw [hbang k c]
    simp only [ne_eq, decide_eq_true_eq]
    have := k2 (k - I - 1) (by omega)
    rwa [show I + 1 + (k - I - 1) = k by omega] at this

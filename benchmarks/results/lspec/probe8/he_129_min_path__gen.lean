set_option maxHeartbeats 200000 in
theorem probe (grid : List (List Nat)) (k : Nat) (h_precond : minPath_precond grid k) :
    minPath_postcond grid k (((walksOf grid.length k).map (fun w => w.map (cellAt grid))).foldl (fun b c => if c < b then c else b) ((walksOf grid.length k).map (fun w => w.map (cellAt grid))).head!) h_precond := by
  have _hne : (walksOf grid.length k).map (fun w => w.map (cellAt grid)) ≠ [] := by
    have _wk : ∀ k, 1 ≤ k → (walksOf grid.length k ≠ [] ∧ ∀ w ∈ walksOf grid.length k, w.getLast!.1 < grid.length ∧ w.getLast!.2 < grid.length) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · refine ⟨?_, ?_⟩
          · simp only [walksOf, gridCells, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range, List.range_eq_nil, not_forall]
            exact ⟨0, by omega, by omega⟩
          · intro w hw
            simp only [walksOf, gridCells, List.mem_map, List.mem_flatMap, List.mem_range] at hw
            obtain ⟨c, ⟨i, hi, j, hj, rfl⟩, rfl⟩ := hw
            simp [hi, hj]
        · obtain ⟨hne, hl⟩ := ih (by omega)
          have hstep : ∀ p : Nat × Nat, p.1 < grid.length → p.2 < grid.length → ∃ q, q ∈ stepsFrom grid.length p := by
            intro p hp1 hp2
            by_cases hj : p.2 + 1 < grid.length
            · exact ⟨(p.1, p.2 + 1), by simp [stepsFrom, gridCells, hp1, hj]⟩
            · exact ⟨(p.1, p.2 - 1), by simp [stepsFrom, gridCells, hp1]; omega⟩
          refine ⟨?_, ?_⟩
          · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
            obtain ⟨q, hq⟩ := hstep w.getLast! (hl w hw).1 (hl w hw).2
            intro h
            rw [walksOf, List.flatMap_eq_nil_iff] at h
            have := h w hw
            rw [List.map_eq_nil_iff] at this
            rw [this] at hq; simp at hq
          · intro w' hw'
            rw [walksOf, List.mem_flatMap] at hw'
            obtain ⟨w, hw, hw'⟩ := hw'
            rw [List.mem_map] at hw'
            obtain ⟨q, hq, rfl⟩ := hw'
            simp only [stepsFrom, gridCells, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hq
            obtain ⟨⟨i, hi, j, hj, rfl⟩, -⟩ := hq
            simp [hi, hj]
    have _h2 : 2 ≤ grid.length := by (try unfold minPath_precond at h_precond); first | exact h_precond.1 | omega
    have _hk : 1 ≤ k := by (try unfold minPath_precond at h_precond); first | exact h_precond.2.2.2 | omega
    simpa using (_wk k _hk).1
  obtain ⟨_hm, _hl⟩ := Refine.foldl_ifmin_head (fun _ _ _ h1 h2 => by first | exact List.lt_trans h1 h2 | exact lt_trans h1 h2) (fun a => by first | exact List.lt_irrefl a | exact lt_irrefl a) ((walksOf grid.length k).map (fun w => w.map (cellAt grid))) _hne
  (try unfold minPath_postcond)
  first
  | exact ⟨_hm, _hl⟩
  | (refine ⟨?_, fun w hw => _hl _ (List.mem_map_of_mem hw)⟩; obtain ⟨w, hw, he⟩ := List.mem_map.mp _hm; exact ⟨w, hw, he⟩)

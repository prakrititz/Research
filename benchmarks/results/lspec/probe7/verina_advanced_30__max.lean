theorem max_get_spec (l : List Nat) (h : l ≠ []) : l.max?.get! ∈ l ∧ ∀ x ∈ l, x ≤ l.max?.get! := by
  cases hm : l.max? with
  | none => exact absurd (List.max?_eq_none_iff.mp hm) h
  | some a =>
    simp only [Option.get!_some]
    refine ⟨List.max?_mem hm, fun x hx => ?_⟩
    first
    | exact (List.max?_eq_some_iff'.mp hm).2 x hx
    | (have := List.le_max?_get_of_mem hx; rwa [Option.get_of_eq_some hm] at this)
    | (have := List.le_max?_get_of_mem hx; simp_all)

theorem mem_windows (nums : List Int) (x : Nat) :
    x ∈ ((List.range nums.length).flatMap (fun start => ((List.range' (start + 1) ((nums.length + 1) - (start + 1))).filter
      (fun stop => (List.range ((stop - start) - 1)).all (fun i => nums[start + i]! < nums[(start + i) + 1]!))).map
      (fun stop => stop - start))) ↔
    ∃ s e, s < e ∧ e ≤ nums.length ∧ (∀ i, i < e - s - 1 → nums[s + i]! < nums[s + i + 1]!) ∧ x = e - s := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_range'_1, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, e, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨s, e, by omega, by omega, fun i hi => h3 i (by omega), rfl⟩
  · rintro ⟨s, e, h1, h2, h3, rfl⟩
    exact ⟨s, by omega, e, ⟨⟨by omega, by omega⟩, fun i hi => h3 i (by omega)⟩, rfl⟩

theorem probe (nums : List Int) (h_precond : longestIncreasingStreak_precond nums) (h1 : ¬ (nums = [])) :
    longestIncreasingStreak_postcond nums (((List.range nums.length).flatMap (fun start => ((List.range' (start + 1) ((nums.length + 1) - (start + 1))).filter (fun stop => (List.range ((stop - start) - 1)).all (fun i => nums[start + i]! < nums[(start + i) + 1]!))).map (fun stop => stop - start))).max?.get!) h_precond := by
  have hn : 0 < nums.length := List.length_pos_iff.mpr h1
  have h1mem : 1 ∈ ((List.range nums.length).flatMap (fun start => ((List.range' (start + 1) ((nums.length + 1) - (start + 1))).filter (fun stop => (List.range ((stop - start) - 1)).all (fun i => nums[start + i]! < nums[(start + i) + 1]!))).map (fun stop => stop - start))) :=
    (mem_windows nums 1).mpr ⟨0, 1, by omega, by omega, fun i hi => by omega, rfl⟩
  obtain ⟨hmem, hmax⟩ := max_get_spec _ (List.ne_nil_of_mem h1mem)
  generalize Option.get! (List.max? _ : Option ℕ) = M at hmem hmax ⊢
  rw [mem_windows] at hmem
  have win : ∀ s e, s < e → e ≤ nums.length → (∀ i, i < e - s - 1 → nums[s + i]! < nums[s + i + 1]!) → e - s ≤ M :=
    fun s e a b c => hmax _ ((mem_windows nums _).mpr ⟨s, e, a, b, c, rfl⟩)
  obtain ⟨s, e, hse, hen, hinc, rfl⟩ := hmem
  unfold longestIncreasingStreak_postcond
  refine ⟨fun h => absurd h h1, fun _ => ?_, ?_⟩
  · simp only [List.any_eq_true, List.mem_range, List.all_eq_true, decide_eq_true_eq]
    refine ⟨s, by omega, by omega, fun i hi => ?_, ?_, ?_⟩
    · have := hinc i (by omega); simpa [Nat.add_assoc] using this
    · by_contra hc
      push_neg at hc
      have := win (s - 1) e (by omega) hen (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have := hc.2; rw [show s - 1 + 0 = s - 1 by omega, show s - 1 + 0 + 1 = s by omega]; omega
        · have := hinc (i - 1) (by omega)
          rw [show s - 1 + i = s + (i - 1) by omega]; exact this)
      omega
    · by_contra hc
      push_neg at hc
      have := win s (e + 1) (by omega) (by omega) (fun i hi => by
        rcases Nat.lt_or_ge i (e - s - 1) with hlt | hge
        · exact hinc i hlt
        · have := hc.2; rw [show s + i = e - 1 by omega, show e - 1 + 1 = e by omega]
          rw [show s + (e - s) - 1 = e - 1 by omega, show s + (e - s) = e by omega] at this; exact this)
      omega
  · simp only [List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    intro st hst
    by_contra hc
    push_neg at hc
    have := win st (st + (e - s) + 1) (by omega) (by omega) (fun i hi => by
      have := hc i (by omega); omega)
    omega

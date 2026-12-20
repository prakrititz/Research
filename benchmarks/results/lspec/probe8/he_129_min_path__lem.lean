theorem foldl_ifmin_facts {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] (htr : ∀ a b c : α, a < b → b < c → a < c) (hirr : ∀ a : α, ¬ a < a)
    (L : List α) : ∀ (init : α) (seen : List α), (∀ c ∈ seen, ¬ c < init) →
    (∀ c ∈ seen ++ L, ¬ c < L.foldl (fun b c => if c < b then c else b) init) ∧
    (L.foldl (fun b c => if c < b then c else b) init = init ∨ L.foldl (fun b c => if c < b then c else b) init ∈ L) := by
  induction L with
  | nil => intro init seen h; exact ⟨by simpa using h, Or.inl rfl⟩
  | cons x t ih =>
    intro init seen h
    simp only [List.foldl_cons]
    by_cases hx : x < init
    · rw [if_pos hx]
      have h' : ∀ c ∈ seen ++ [x], ¬ c < x := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · intro hcx; exact h c hc (htr _ _ _ hcx hx)
        · have : c = x := by simpa using hc
          subst this; exact hirr c
      obtain ⟨h1, h2⟩ := ih x (seen ++ [x]) h'
      refine ⟨fun c hc => h1 c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto), ?_⟩
      rcases h2 with h2 | h2
      · right; rw [h2]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h2
    · rw [if_neg hx]
      have h' : ∀ c ∈ seen ++ [x], ¬ c < init := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h c hc
        · have : c = x := by simpa using hc
          subst this; exact hx
      obtain ⟨h1, h2⟩ := ih init (seen ++ [x]) h'
      refine ⟨fun c hc => h1 c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto), ?_⟩
      rcases h2 with h2 | h2
      · left; exact h2
      · right; exact List.mem_cons_of_mem _ h2

/-- the `if c < b then c else b` fold from the head of a nonempty list: a member, and nothing in the list is below it -/
theorem foldl_ifmin_head {α : Type} [LT α] [DecidableRel (α := α) (· < ·)] [Inhabited α] (htr : ∀ a b c : α, a < b → b < c → a < c)
    (hirr : ∀ a : α, ¬ a < a) (L : List α) (hne : L ≠ []) :
    L.foldl (fun b c => if c < b then c else b) L.head! ∈ L ∧
    ∀ c ∈ L, ¬ c < L.foldl (fun b c => if c < b then c else b) L.head! := by
  obtain ⟨h1, h2⟩ := foldl_ifmin_facts htr hirr L L.head! [] (by simp)
  refine ⟨?_, fun c hc => h1 c (by simpa using hc)⟩
  rcases h2 with h2 | h2
  · rw [h2]; cases L with
    | nil => exact absurd rfl hne
    | cons a t => exact List.mem_cons_self
  · exact h2

theorem probe_lex (L : List (List Nat)) (hne : L ≠ []) :
    L.foldl (fun b c => if c < b then c else b) L.head! ∈ L ∧
    ∀ c ∈ L, ¬ c < L.foldl (fun b c => if c < b then c else b) L.head! :=
  foldl_ifmin_head (fun _ _ _ => List.lt_trans) (fun a => List.lt_irrefl a) L hne

theorem probe_walks (grid : List (List Nat)) (k : Nat) (h_precond : minPath_precond grid k) :
    walksOf grid.length k ≠ [] := by
  obtain ⟨h2, -, -, hk⟩ := h_precond
  have hlast : ∀ k, 1 ≤ k → (walksOf grid.length k ≠ [] ∧ ∀ w ∈ walksOf grid.length k,
      w.getLast!.1 < grid.length ∧ w.getLast!.2 < grid.length) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · refine ⟨?_, ?_⟩
        · simp only [walksOf, gridCells, ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range,
            List.map_eq_nil_iff, List.range_eq_nil, not_forall]
          exact ⟨0, by omega, by omega⟩
        · intro w hw
          simp only [walksOf, gridCells, List.mem_map, List.mem_flatMap, List.mem_range] at hw
          obtain ⟨c, ⟨i, hi, j, hj, rfl⟩, rfl⟩ := hw
          simp [hi, hj]
      · obtain ⟨hne, hl⟩ := ih (by omega)
        have hstep : ∀ p : Nat × Nat, p.1 < grid.length → p.2 < grid.length →
            ∃ q, q ∈ stepsFrom grid.length p := by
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
  exact (hlast k hk).1

theorem probe_full (grid : List (List Nat)) (k : Nat) (h_precond : minPath_precond grid k) :
    minPath_postcond grid k (((walksOf grid.length k).map (fun w => w.map (cellAt grid))).foldl (fun b c => if c < b then c else b) ((walksOf grid.length k).map (fun w => w.map (cellAt grid))).head!) h_precond := by
  have hne := probe_walks grid k h_precond
  obtain ⟨hm, hl⟩ := foldl_ifmin_head (fun _ _ _ => List.lt_trans) (fun a => List.lt_irrefl a)
    ((walksOf grid.length k).map (fun w => w.map (cellAt grid))) (by simpa using hne)
  unfold minPath_postcond
  refine ⟨?_, fun w hw => hl _ (List.mem_map_of_mem hw)⟩
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
  exact ⟨w, hw, he⟩

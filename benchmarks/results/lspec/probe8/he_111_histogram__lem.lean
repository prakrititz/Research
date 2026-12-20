/-- most frequent items with their counts (dedup, filter by the maximal count, pair with the count) -/
theorem mode_pairs_spec {α : Type} [DecidableEq α] (ws : List α) (best : Nat)
    (hle : ∀ w ∈ ws, ws.count w ≤ best) (hatt : best = 0 ∨ ∃ v ∈ ws, ws.count v = best) :
    (ws = [] → (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)) = []) ∧
    (ws ≠ [] → (∀ p ∈ (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)),
        p.1 ∈ ws ∧ p.2 = ws.count p.1 ∧ ∀ w ∈ ws, ws.count w ≤ p.2) ∧
      (∀ w ∈ ws, (∀ v ∈ ws, ws.count v ≤ ws.count w) →
        ∃ p ∈ (ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w)), p.1 = w) ∧
      (((ws.dedup.filter (fun w => ws.count w == best)).map (fun w => (w, ws.count w))).map Prod.fst).Nodup) := by
  refine ⟨fun h => by subst h; simp, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    simp only [List.mem_map, List.mem_filter, List.mem_dedup, beq_iff_eq] at hp
    obtain ⟨w, ⟨hw, hc⟩, rfl⟩ := hp
    exact ⟨hw, rfl, fun v hv => hc ▸ hle v hv⟩
  · intro w hw hmax
    refine ⟨(w, ws.count w), ?_, rfl⟩
    simp only [List.mem_map, List.mem_filter, List.mem_dedup, beq_iff_eq]
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    apply le_antisymm (hle w hw)
    rcases hatt with h0 | ⟨v, hv, hvb⟩
    · omega
    · rw [← hvb]; exact hmax v hv
  · rw [List.map_map]
    have : (Prod.fst ∘ fun w => (w, ws.count w)) = id := rfl
    rw [this, List.map_id]
    exact (List.nodup_dedup ws).filter _

theorem count_le_foldl_max {α : Type} [DecidableEq α] (ws : List α) :
    (∀ w ∈ ws, ws.count w ≤ (ws.map (fun w => ws.count w)).foldl max 0) ∧
    ((ws.map (fun w => ws.count w)).foldl max 0 = 0 ∨ ∃ v ∈ ws, ws.count v = (ws.map (fun w => ws.count w)).foldl max 0) := by
  obtain ⟨h1, -, h3⟩ := Refine.foldl_max_facts (ws.map (fun w => ws.count w)) 0
  refine ⟨fun w hw => h3 _ (List.mem_map_of_mem hw), ?_⟩
  rcases h1 with h | h
  · exact Or.inl h
  · right; obtain ⟨v, hv, he⟩ := List.mem_map.mp h; exact ⟨v, hv, he⟩

theorem probe (test : String) (h_precond : histogram_precond test) :
    histogram_postcond test ((((test.splitOn " ").filter (fun w => w != "")).dedup.filter (fun w => (((test.splitOn " ").filter (fun w => w != "")).count w) == ((((test.splitOn " ").filter (fun w => w != "")).map (fun w => ((test.splitOn " ").filter (fun w => w != "")).count w)).foldl max 0))).map (fun w => (w, ((test.splitOn " ").filter (fun w => w != "")).count w))) h_precond := by
  unfold histogram_postcond
  generalize (test.splitOn " ").filter (fun w => w != "") = ws
  obtain ⟨h1, h2⟩ := count_le_foldl_max ws
  exact mode_pairs_spec ws _ h1 h2

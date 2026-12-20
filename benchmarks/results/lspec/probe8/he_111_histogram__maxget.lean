-- GPT-5.4 (he8_1221) first reply on he_111: the reference closed form with the top count as `max(...)` (max?.get!)
-- and the filter as a Prop equality; a filter-predicate-agnostic version of Refine.mode_pairs_spec
theorem mode_pairs_gen {α : Type} [DecidableEq α] (ws : List α) (best : Nat) (p : α → Bool)
    (hp : ∀ w, p w = true ↔ ws.count w = best)
    (hle : ∀ w ∈ ws, ws.count w ≤ best) (hatt : best = 0 ∨ ∃ v ∈ ws, ws.count v = best) :
    (ws = [] → (ws.dedup.filter p).map (fun w => (w, ws.count w)) = []) ∧
    (ws ≠ [] → (∀ q ∈ (ws.dedup.filter p).map (fun w => (w, ws.count w)),
        q.1 ∈ ws ∧ q.2 = ws.count q.1 ∧ ∀ w ∈ ws, ws.count w ≤ q.2) ∧
      (∀ w ∈ ws, (∀ v ∈ ws, ws.count v ≤ ws.count w) →
        ∃ q ∈ (ws.dedup.filter p).map (fun w => (w, ws.count w)), q.1 = w) ∧
      (((ws.dedup.filter p).map (fun w => (w, ws.count w))).map Prod.fst).Nodup) := by
  have hf : ws.dedup.filter p = ws.dedup.filter (fun w => ws.count w == best) := by
    apply List.filter_congr; intro w _; rw [Bool.eq_iff_iff, hp, beq_iff_eq]
  rw [hf]; exact Refine.mode_pairs_spec ws best hle hatt

theorem count_le_max_get {α : Type} [DecidableEq α] (ws : List α) :
    (∀ w ∈ ws, ws.count w ≤ (ws.map (fun w => ws.count w)).max?.get!) ∧
    ((ws.map (fun w => ws.count w)).max?.get! = 0 ∨
      ∃ v ∈ ws, ws.count v = (ws.map (fun w => ws.count w)).max?.get!) := by
  by_cases h : ws = []
  · subst h; simp
  · have hne : ws.map (fun w => ws.count w) ≠ [] := by simpa using h
    obtain ⟨hm, hle⟩ := Refine.max_get_spec _ hne
    refine ⟨fun w hw => hle _ (List.mem_map_of_mem hw), Or.inr ?_⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    exact ⟨v, hv, he⟩

theorem probe (test : String) (h_precond : histogram_precond test) :
    histogram_postcond test (let ws := (test.splitOn " ").filter (fun w => w != ""); let m := (ws.map (fun w => ws.count w)).max?.get!; (ws.dedup.filter (fun w => (ws.count w) = m)).map (fun w => (w, ws.count w))) h_precond := by
  (try unfold histogram_postcond); (try dsimp only)
  first
  | exact mode_pairs_gen _ _ _ (fun w => by simp) (count_le_max_get _).1 (count_le_max_get _).2
  | exact mode_pairs_gen _ _ _ (fun w => by simp) (Refine.count_le_foldl_max _).1 (Refine.count_le_foldl_max _).2

-- the same with the reference's `foldl max 0` and `==` filter (must keep working)
theorem probe_ref (test : String) (h_precond : histogram_precond test) :
    histogram_postcond test ((((test.splitOn " ").filter (fun w => w != "")).dedup.filter (fun w => (((test.splitOn " ").filter (fun w => w != "")).count w) == ((((test.splitOn " ").filter (fun w => w != "")).map (fun w => ((test.splitOn " ").filter (fun w => w != "")).count w)).foldl max 0))).map (fun w => (w, ((test.splitOn " ").filter (fun w => w != "")).count w))) h_precond := by
  (try unfold histogram_postcond); (try dsimp only)
  first
  | exact mode_pairs_gen _ _ _ (fun w => by simp) (count_le_max_get _).1 (count_le_max_get _).2
  | exact mode_pairs_gen _ _ _ (fun w => by simp) (Refine.count_le_foldl_max _).1 (Refine.count_le_foldl_max _).2

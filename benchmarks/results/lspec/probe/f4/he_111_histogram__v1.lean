theorem probe (test : String) (ws : List String) (max_count : Nat) (max_words : List String) (h_precond : histogram_precond test) (h1 : ws = (test.splitOn " ").filter (fun w => w != "")) (h3 : ¬ ws = []) (h5 : max_count = (ws.map (fun w => ws.count w)).max?.get!) (h7 : max_words = (ws.filter (fun w => decide (ws.count w = max_count))).dedup) :
    histogram_postcond test (max_words.map (fun w => (w, max_count))) h_precond := by
  have _hm := Refine.max_get_mem (ws.map (fun w => ws.count w)) (by simp_all)
  have _hle := fun x hx => Refine.le_max_get_of_mem (ws.map (fun w => ws.count w)) x hx
  rw [← h5] at _hm _hle
  simp only [List.mem_map] at _hm _hle
  subst h7
  unfold histogram_postcond
  rw [← h1]
  simp only [List.mem_map, List.mem_dedup, List.mem_filter, decide_eq_true_eq, List.map_map, Function.comp_def]
  refine ⟨fun h => absurd h h3, fun _ => ⟨?_, ?_, ?_⟩⟩
  · aesop
  · intro w hw hmx
    obtain ⟨u, hu, hcu⟩ := _hm
    exact ⟨_, ⟨w, ⟨hw, le_antisymm (_hle _ ⟨w, hw, rfl⟩) (hcu ▸ hmx u hu)⟩, rfl⟩, rfl⟩
  · simpa using List.nodup_dedup _

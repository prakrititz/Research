theorem probe (test : String) (ws : List String) (max_count : Nat) (max_words : List String) (h_precond : histogram_precond test) (h1 : ws = (test.splitOn " ").filter (fun w => w != "")) (h3 : ¬ ws = []) (h5 : max_count = (ws.map (fun w => ws.count w)).max?.get!) (h7 : max_words = (ws.filter (fun w => decide (ws.count w = max_count))).dedup) :
    histogram_postcond test (max_words.map (fun w => (w, max_count))) h_precond := by
  have _hne : (ws.map (fun w => ws.count w)) ≠ [] := by simp_all
  subst h7
  rw [h5]
  simp only [← Refine.eq_max_get_iff _ _ _hne] at *
  unfold histogram_postcond
  rw [← h1]
  simp only [List.mem_map, List.mem_dedup, List.mem_filter, decide_eq_true_eq, List.map_map, Function.comp_def, Refine.eq_max_get_iff _ _ _hne, List.forall_mem_map, List.forall_exists_index, and_imp]
  have _hd := List.nodup_dedup (ws.filter (fun w => decide (ws.count w = (ws.map (fun w => ws.count w)).max?.get!)))
  aesop

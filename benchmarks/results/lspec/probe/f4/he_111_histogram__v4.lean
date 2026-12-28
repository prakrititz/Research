theorem probe (test : String) (ws : List String) (max_count : Nat) (max_words : List String) (h_precond : histogram_precond test) (h1 : ws = (test.splitOn " ").filter (fun w => w != "")) (h3 : ¬ ws = []) (h5 : max_count = (ws.map (fun w => ws.count w)).max?.get!) (h7 : max_words = (ws.filter (fun w => decide (ws.count w = max_count))).dedup) :
    histogram_postcond test (max_words.map (fun w => (w, max_count))) h_precond := by
  have _hne : (ws.map (fun w => ws.count w)) ≠ [] := by simp_all
  have _hd := List.nodup_dedup (ws.filter (fun w => decide (ws.count w = max_count)))
  subst h7
  unfold histogram_postcond
  rw [← h1]
  have _eq := fun m => Refine.eq_max_get_iff (ws.map (fun w => ws.count w)) m _hne
  rw [← h5] at _eq
  simp only [List.mem_map, List.mem_dedup, List.mem_filter, decide_eq_true_eq, List.map_map, Function.comp_def, List.map_id'] at _eq ⊢
  aesop (add safe (by omega))

set_option maxHeartbeats 200000 in
theorem probe (test : String) (h_precond : histogram_precond test) :
    histogram_postcond test (let ws := (test.splitOn " ").filter (fun w => w != ""); let m := (ws.map (fun w => ws.count w)).max?.get!; (ws.dedup.filter (fun w => (ws.count w) = m)).map (fun w => (w, ws.count w))) h_precond := by
  (try unfold histogram_postcond); (try dsimp only)
  exact Refine.mode_pairs_gen _ _ _ (fun w => by simp) (Refine.count_le_max_get _).1 (Refine.count_le_max_get _).2

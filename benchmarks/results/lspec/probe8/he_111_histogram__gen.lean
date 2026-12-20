set_option maxHeartbeats 200000 in
theorem probe (test : String) (h_precond : histogram_precond test) :
    histogram_postcond test ((((test.splitOn " ").filter (fun w => w != "")).dedup.filter (fun w => (((test.splitOn " ").filter (fun w => w != "")).count w) == ((((test.splitOn " ").filter (fun w => w != "")).map (fun w => ((test.splitOn " ").filter (fun w => w != "")).count w)).foldl max 0))).map (fun w => (w, ((test.splitOn " ").filter (fun w => w != "")).count w))) h_precond := by
  (try unfold histogram_postcond)
  generalize ((test.splitOn " ").filter (fun w => w != "")) = _ws
  exact Refine.mode_pairs_spec _ws _ (Refine.count_le_foldl_max _ws).1 (Refine.count_le_foldl_max _ws).2

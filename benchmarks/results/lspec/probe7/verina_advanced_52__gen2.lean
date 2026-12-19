set_option maxHeartbeats 200000 in
theorem probe (nums : List Nat) (k : Nat) (target_nums : List Nat) (m : Nat) (h_precond : minOperations_precond nums k) (h1 : ¬ (k = 0)) (h4 : target_nums = (List.range k).map (fun _c1 => _c1 + 1)) (h6 : m = ((List.range (nums.length + 1)).find? (fun r => target_nums.all (fun n => List.elem n ((nums.reverse).take r)))).getD 0) :
    minOperations_postcond nums k m h_precond := by
  (try subst_vars); find_range_facts
  obtain ⟨hf1, hf2, hf3⟩ := hfind ⟨_, Nat.lt_succ_self _, by simp_all [minOperations_precond, List.take_of_length_le]⟩
  generalize ((List.range _).find? _).getD _ = _m at *
  (try unfold minOperations_postcond at *); (try dsimp only)
  (repeat' apply And.intro) <;> (try split) <;> first | exact hf1 | simpa using hf2 _ (by omega) | ((obtain rfl : _m = 0 := by omega); simp_all; first | omega | (have := ‹∀ x, _ ≤ x› 0; omega)) | simp_all | grind

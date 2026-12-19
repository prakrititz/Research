set_option maxHeartbeats 200000 in
theorem probe0 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) :
    SlopeSearch_postcond a key ((-1, -1)) h_precond := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := Refine.all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all

set_option maxHeartbeats 200000 in
theorem probe1 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) (h3 : ¬ (a.all (fun x => x.all (fun e => e ≠ key)))) :
    SlopeSearch_postcond a key ((-1, -1)) h_precond := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := Refine.all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all

set_option maxHeartbeats 200000 in
theorem probe2 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) (h3 : ¬ (a.all (fun x => x.all (fun e => e ≠ key)))) (h21 : ¬ (¬ (a[0]!.all (fun e => e ≠ key)))) :
    (fun (r : Nat) => (r < a.size) ∧ (¬ (a[r]!.all (fun e => e ≠ key)))) (0) := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := Refine.all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all


theorem all_all_ne_of_no_index {α : Type} [Inhabited α] [DecidableEq α] (a : Array (Array α)) (key : α)
    (hsz : List.Pairwise (fun x y => x.size = y.size) a.toList) (h0 : 0 < a.size)
    (h : ¬ ∃ i, i < a.size ∧ ∃ j, j < a[0]!.size ∧ (a[i]!)[j]! = key) :
    a.all (fun x => x.all (fun e => e ≠ key)) = true := by
  rw [Array.all_eq_true]; intro i hi
  rw [Array.all_eq_true]; intro j hj
  simp only [ne_eq, decide_eq_true_eq]
  intro he
  apply h
  refine ⟨i, hi, j, ?_, ?_⟩
  · rw [getElem!_pos a 0 h0]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hj
    · have := List.pairwise_iff_getElem.mp hsz 0 i (by simpa using h0) (by simpa using hi) hpos
      simp only [Array.getElem_toList] at this
      omega
  · rw [getElem!_pos a i hi, getElem!_pos a[i] j hj]; exact he

theorem probe0 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) :
    SlopeSearch_postcond a key ((-1, -1)) h_precond := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all

theorem probe1 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) (h3 : ¬ (a.all (fun x => x.all (fun e => e ≠ key)))) :
    SlopeSearch_postcond a key ((-1, -1)) h_precond := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all

theorem probe2 (a : Array (Array Int)) (key : Int) (h_precond : SlopeSearch_precond a key) (h1 : ¬ (∃ i, (i < a.size) ∧ (∃ j, (j < a[0]!.size) ∧ ((a[i]!)[j]! = key)))) (h3 : ¬ (a.all (fun x => x.all (fun e => e ≠ key)))) (h21 : ¬ (¬ (a[0]!.all (fun e => e ≠ key)))) :
    (fun (r : Nat) => (r < a.size) ∧ (¬ (a[r]!.all (fun e => e ≠ key)))) (0) := by
  (try unfold SlopeSearch_precond at h_precond); (try casesm* _ ∧ _)
  have _hall := all_all_ne_of_no_index a key (by assumption) (by omega) h1
  (try unfold SlopeSearch_postcond at *)
  simp_all

theorem probe (arr : Array Int) (i : Nat) (acc : Array Int) (h_precond : findEvenNumbers_precond arr) (h1i : ((i ≤ arr.size) ∧ (acc.toList = ((arr.toList.take i).filter isEven)))) (h1g : ¬ (i < arr.size)) :
    findEvenNumbers_postcond arr (acc) h_precond := by
  obtain ⟨hi, hacc⟩ := h1i
  have hacc' : acc.toList = arr.toList.filter isEven := by
    rw [hacc, List.take_of_length_le (by simp; omega)]
  unfold findEvenNumbers_postcond
  simp only [← Array.all_toList, hacc', List.all_eq_true, decide_eq_true_eq, List.mem_filter]
  (repeat' apply And.intro) <;> intros <;> (try casesm* _ ∧ _) <;> first | grind [List.count_filter, Refine.idxOf_filter_le] | (refine Refine.idxOf_filter_le _ _ _ _ ‹_› ‹_›)

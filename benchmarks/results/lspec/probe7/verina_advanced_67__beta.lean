set_option maxHeartbeats 200000 in
theorem probe0 (s : String) (i : Nat) (acc : List (Char × Nat)) (h_precond : runLengthEncode_precond s) (h1i : ((i ≤ s.toList.length) ∧ ((∀ pair ∈ acc, pair.snd > 0) ∧ ((∀ (j : Nat), (j < (acc.length - 1)) → (acc[j]!.fst ≠ acc[j + 1]!.fst)) ∧ ((decodeRLE acc) = (String.mk (s.toList.take i))))))) (h1g : (i < s.toList.length)) (h2 : ((acc.length = 0) ∨ (acc[acc.length - 1]!.fst ≠ s.toList[i]!))) :
    (fun (i : Nat) (acc : List (Char × Nat)) => (i ≤ s.toList.length) ∧ ((∀ pair ∈ acc, pair.snd > 0) ∧ ((∀ (j : Nat), (j < (acc.length - 1)) → (acc[j]!.fst ≠ acc[j + 1]!.fst)) ∧ ((decodeRLE acc) = (String.mk (s.toList.take i)))))) (((i + 1, acc ++ [(s.toList[i]!, 1)]))).1 (((i + 1, acc ++ [(s.toList[i]!, 1)]))).2 ∧ (fun (i : Nat) (acc : List (Char × Nat)) => s.toList.length - i) (((i + 1, acc ++ [(s.toList[i]!, 1)]))).1 (((i + 1, acc ++ [(s.toList[i]!, 1)]))).2 < (s.toList.length - i) := by
  have str_mk_append : ∀ (a b : List Char), String.mk (a ++ b) = String.mk a ++ String.mk b := by
    intro a b; apply String.ext; rw [String.toList_append]; simp only [Refine.string_toList_mk]
  have f_append : ∀ xs ys, decodeRLE (xs ++ ys) = decodeRLE xs ++ decodeRLE ys := by
    intro xs ys; induction xs with
    | nil => simp [decodeRLE]
    | cons p t ih => simp only [List.cons_append, decodeRLE, ih]; first | rw [String.append_assoc] | simp [List.append_assoc]
  (try dsimp only)
  (try intros); (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> (try intros) <;> first
    | omega
    | (rw [f_append, ‹decodeRLE _ = _›, Refine.take_succ_bang _ _ (by omega), str_mk_append]; simp [decodeRLE])
    | (simp only [List.mem_append, List.mem_singleton] at *; grind)
    | (simp only [List.length_append, List.length_singleton] at *
       rename_i j hj
       rcases Nat.lt_or_ge (j + 1) acc.length with h' | h'
       · rw [Refine.getElem_bang_append_lt _ _ _ (by omega), Refine.getElem_bang_append_lt _ _ _ h']; grind
       · have hj' : j + 1 = acc.length := by omega
         rw [Refine.getElem_bang_append_lt _ _ _ (by omega), hj', Refine.getElem_bang_append_length]
         simp only [List.getElem!_cons_zero]; rcases ‹_ ∨ _› with h | h
         · omega
         · rwa [show j = acc.length - 1 by omega])


set_option maxHeartbeats 200000 in
theorem probe1 (s : String) (i : Nat) (acc : List (Char × Nat)) (h_precond : runLengthEncode_precond s) (h1i : ((i ≤ s.toList.length) ∧ ((∀ pair ∈ acc, pair.snd > 0) ∧ ((∀ (j : Nat), (j < (acc.length - 1)) → (acc[j]!.fst ≠ acc[j + 1]!.fst)) ∧ ((decodeRLE acc) = (String.mk (s.toList.take i))))))) (h1g : (i < s.toList.length)) (h2 : ((acc.length = 0) ∨ (acc[acc.length - 1]!.fst ≠ s.toList[i]!))) :
    (fun (i : Nat) (acc : List (Char × Nat)) => (i ≤ s.toList.length) ∧ ((∀ pair ∈ acc, pair.snd > 0) ∧ ((∀ (j : Nat), (j < (acc.length - 1)) → (acc[j]!.fst ≠ acc[j + 1]!.fst)) ∧ ((decodeRLE acc) = (String.mk (s.toList.take i)))))) (((i + 1, acc ++ [(s.toList[i]!, 1)]))).1 (((i + 1, acc ++ [(s.toList[i]!, 1)]))).2 ∧ (fun (i : Nat) (acc : List (Char × Nat)) => s.toList.length - i) (((i + 1, acc ++ [(s.toList[i]!, 1)]))).1 (((i + 1, acc ++ [(s.toList[i]!, 1)]))).2 < (s.toList.length - i) := by
  have str_mk_append : ∀ (a b : List Char), String.mk (a ++ b) = String.mk a ++ String.mk b := by
    intro a b; apply String.ext; rw [String.toList_append]; simp only [Refine.string_toList_mk]
  have f_append : ∀ xs ys, decodeRLE (xs ++ ys) = decodeRLE xs ++ decodeRLE ys := by
    intro xs ys; induction xs with
    | nil => simp [decodeRLE]
    | cons p t ih => simp only [List.cons_append, decodeRLE, ih]; first | rw [String.append_assoc] | simp [List.append_assoc]
  (try beta_reduce); (try simp -simprocs only [] )
  (try intros); (try casesm* _ ∧ _)
  (repeat' apply And.intro) <;> (try intros) <;> first
    | omega
    | (rw [f_append, ‹decodeRLE _ = _›, Refine.take_succ_bang _ _ (by omega), str_mk_append]; simp [decodeRLE])
    | (simp only [List.mem_append, List.mem_singleton] at *; grind)
    | (simp only [List.length_append, List.length_singleton] at *
       rename_i j hj
       rcases Nat.lt_or_ge (j + 1) acc.length with h' | h'
       · rw [Refine.getElem_bang_append_lt _ _ _ (by omega), Refine.getElem_bang_append_lt _ _ _ h']; grind
       · have hj' : j + 1 = acc.length := by omega
         rw [Refine.getElem_bang_append_lt _ _ _ (by omega), hj', Refine.getElem_bang_append_length]
         simp only [List.getElem!_cons_zero]; rcases ‹_ ∨ _› with h | h
         · omega
         · rwa [show j = acc.length - 1 by omega])

theorem second_occ_findIdx {α : Type} [DecidableEq α] [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length)
    (hnd : List.Pairwise (fun a b => a ≠ b) (l.take i)) (hmem : l[i]! ∈ l.take i)
    (p : α × Nat → Bool) (hp : ∀ x j, p (x, j) = decide (x = l[i]! ∧ j ≠ l.idxOf l[i]!)) :
    l.zipIdx.findIdx p = i := by
  have hci : l[i]! = l[i] := getElem!_pos l i hi
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take] at hj0
  replace hj0 : j0 < i := by omega
  rw [List.getElem_take] at hj0e
  have huniq : ∀ a b, a < i → b < i → l[a]! = l[b]! → a = b := by
    intro a b ha hb hab
    rw [getElem!_pos l a (by omega), getElem!_pos l b (by omega)] at hab
    by_contra hne
    rw [List.pairwise_iff_getElem] at hnd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hnd a b (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab)
    · exact hnd b a (by simp; omega) (by simp; omega) h (by simpa [List.getElem_take] using hab.symm)
  have hlt : l.idxOf l[i]! < l.length := List.idxOf_lt_length_of_mem (List.mem_of_mem_take hmem)
  have hget : l[l.idxOf l[i]!] = l[i]! := List.getElem_idxOf hlt
  have hle : l.idxOf l[i]! ≤ j0 := by
    by_contra h
    push_neg at h
    have := List.not_of_lt_findIdx (p := (· == l[i]!)) (xs := l) (i := j0) h
    simp [hj0e, hci] at this
  have hidx : l.idxOf l[i]! = j0 := by
    apply huniq _ _ (by omega) hj0
    rw [getElem!_pos l _ hlt, hget, getElem!_pos l j0 (by omega), hj0e, hci]
  rw [List.findIdx_eq (by simpa using hi)]
  simp only [List.getElem_zipIdx, hp, Nat.zero_add, decide_eq_true_eq]
  refine ⟨⟨hci.symm, by omega⟩, fun j hj => ?_⟩
  simp only [decide_eq_false_iff_not, not_and, not_not]
  intro hjc
  rw [hidx]
  apply huniq j j0 hj hj0
  rw [getElem!_pos l j (by omega), hjc, getElem!_pos l j0 (by omega), hj0e]

theorem probe (s : String) (i : Nat) (res : Option Char) (h_precond : findFirstRepeatedChar_precond s) (h1i : ((i ≤ s.length) ∧ (match res with | none => List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i) | some c => let cs := s.toList; let secondIdx := cs.zipIdx.findIdx (fun (x, j) => (x = c) ∧ (j ≠ (cs.idxOf c))); ((cs.count c) ≥ 2) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (cs.take secondIdx))))) (h1g : ((res = none) ∧ (i < s.length))) (h2 : (s.toList[i]! ∈ (s.toList.take i))) :
    (fun (i : Nat) (res : Option Char) => (i ≤ s.length) ∧ (match res with | none => List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (s.toList.take i) | some c => let cs := s.toList; let secondIdx := cs.zipIdx.findIdx (fun (x, j) => (x = c) ∧ (j ≠ (cs.idxOf c))); ((cs.count c) ≥ 2) ∧ (List.Pairwise (fun _c1 _c2 => _c1 ≠ _c2) (cs.take secondIdx)))) (((i + 1, some s.toList[i]!))).1 (((i + 1, some s.toList[i]!))).2 ∧ (fun (i : Nat) (res : Option Char) => s.length - i) (((i + 1, some s.toList[i]!))).1 (((i + 1, some s.toList[i]!))).2 < (s.length - i) := by
  obtain ⟨hres, hlt⟩ := h1g
  subst hres
  obtain ⟨hle, hnd⟩ := h1i
  simp only at hnd
  have hi : i < s.toList.length := by simpa [String.length] using hlt
  dsimp only
  refine ⟨⟨by simp only [String.length] at *; omega, ?_⟩, by simp only [String.length] at *; omega⟩
  rw [second_occ_findIdx s.toList i hi hnd h2 _ (fun x j => rfl)]
  refine ⟨?_, hnd⟩
  have hsub := (List.take_sublist (i + 1) s.toList).count_le s.toList[i]!
  rw [Refine.take_succ_bang s.toList i hi, List.count_append, List.count_singleton_self] at hsub
  have hpos := List.count_pos_iff.mpr h2
  omega

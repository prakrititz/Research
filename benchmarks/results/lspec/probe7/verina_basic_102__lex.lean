theorem zipIdx_take_all_drop {α : Type} [Inhabited α] (l : List α) (i : Nat) (R : α → α → Bool)
    (h : ∀ i' j, i' < i → i' < j → j < l.length → R l[i']! l[j]! = true) :
    ((l.take i).zipIdx.all (fun x => (l.drop (x.2 + 1)).all (fun b => R x.1 b))) = true := by
  rw [List.all_eq_true]
  rintro ⟨a, i'⟩ hm
  rw [List.mem_iff_getElem] at hm
  obtain ⟨n, hn, he⟩ := hm
  simp only [List.length_zipIdx, List.length_take] at hn
  simp only [List.getElem_zipIdx, List.getElem_take, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.all_eq_true]
  intro b hb
  rw [Refine.mem_drop_bang] at hb
  obtain ⟨k, h1, h2, rfl⟩ := hb
  have := h n k (by omega) (by omega) h2
  simpa [getElem!_pos l n (by omega)] using this

theorem drop_take_all {α : Type} [Inhabited α] (l : List α) (i j : Nat) (p : α → Bool)
    (h : ∀ k, i < k → k < j → k < l.length → p l[k]! = true) :
    ((l.drop (i + 1)).take (j - i - 1)).all p = true := by
  rw [List.all_eq_true]
  intro b hb
  have hb' := List.mem_of_mem_take hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨n, hn, rfl⟩ := hb
  simp only [List.length_take, List.length_drop] at hn
  have := h (i + 1 + n) (by omega) (by omega) (by omega)
  simpa [List.getElem_take, List.getElem_drop, getElem!_pos l (i + 1 + n) (by omega)] using this

-- the postcondition's own (match-lambda) form, to check `exact` unifies with it
example (nums : Array Int) (target : Int) (i : Nat)
    (h : ∀ i' j, i' < i → i' < j → j < nums.toList.length → nums.toList[i']! + nums.toList[j]! ≠ target) :
    (nums.toList.take i).zipIdx.all (fun ⟨a, i'⟩ =>
      (nums.toList.drop (i' + 1)).all (fun b => a + b ≠ target)) = true :=
  zipIdx_take_all_drop nums.toList i (fun a b => decide (a + b ≠ target)) (fun i' j a b c => by simpa using h i' j a b c)

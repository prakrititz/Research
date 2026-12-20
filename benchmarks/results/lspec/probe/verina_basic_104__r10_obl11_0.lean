/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case left.right.left
m1 m2 u : Map ℤ ℤ
es : List (ℤ × ℤ)
i : ℕ
acc : List (ℤ × ℤ)
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
h4 : es = u.entries.mergeSort fun a b => decide (a.1 ≤ b.1)
h7i :
  i ≤ u.entries.length ∧
    List.Pairwise (fun a b => a.1 ≤ b.1) acc ∧
      ∀ (k : ℤ), find? { entries := acc } k = find? { entries := List.take i u.entries } k
h7g : i < u.entries.length
h8 : find? { entries := acc } u.entries[i]!.1 = none
h9 : ∀ j < acc.length, acc[j]!.1 ≤ u.entries[i]!.1
⊢ List.Pairwise (fun a b => a.1 ≤ b.1) (_root_.insert { entries := acc } u.entries[i]!.1 u.entries[i]!.2).entries

case left.right.right
m1 m2 u : Map ℤ ℤ
es : List (ℤ × ℤ)
i : ℕ
acc : List (ℤ × ℤ)
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
h4 : es = u.entries.mergeSort fun a b => decide (a.1 ≤ b.1)
h7i :
  i ≤ u.entries.length ∧
    List.Pairwise (fun a b => a.1 ≤ b.1) acc ∧
      ∀ (k : ℤ), find? { entries := acc } k = find? { entries := List.take i u.entries } k
h7g : i < u.entries.length
h8 : find? { entries := acc } u.entries[i]!.1 = none
h9 : ∀ j < acc.length, acc[j]!.1 ≤ u.entries[i]!.1
⊢ ∀ (k : ℤ),
    find? { entries := (_root_.insert { entries := acc } u.entries[i]!.1 u.entries[i]!.2).entries } k =
      find? { entries := List.take (i + 1) u.entries } k
-/
theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (u : Map Int Int) (es : List (Int × Int)) (i : Nat) (acc : List (Int × Int)) (h_precond : update_map_precond m1 m2) (h1 : (u = (m2.entries.foldl (fun acc p => insert acc p.1 p.2) m1))) (h4 : (es = (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))))) (h7i : ((i ≤ u.entries.length) ∧ ((List.Pairwise (fun a b => a.1 ≤ b.1) acc) ∧ (∀ (k : Int), (find? (Map.mk acc) k) = (find? (Map.mk (u.entries.take i)) k))))) (h7g : (i < u.entries.length)) (h8 : ((find? (Map.mk acc) u.entries[i]!.1) = none)) (h9 : (∀ j < acc.length, acc[j]!.1 ≤ u.entries[i]!.1)) :
    (fun (i : Nat) (acc : List (Int × Int)) => (i ≤ u.entries.length) ∧ ((List.Pairwise (fun a b => a.1 ≤ b.1) acc) ∧ (∀ (k : Int), (find? (Map.mk acc) k) = (find? (Map.mk (u.entries.take i)) k)))) (((i + 1, (insert (Map.mk acc) u.entries[i]!.1 u.entries[i]!.2).entries))).1 (((i + 1, (insert (Map.mk acc) u.entries[i]!.1 u.entries[i]!.2).entries))).2 ∧ (fun (i : Nat) (acc : List (Int × Int)) => u.entries.length - i) (((i + 1, (insert (Map.mk acc) u.entries[i]!.1 u.entries[i]!.2).entries))).1 (((i + 1, (insert (Map.mk acc) u.entries[i]!.1 u.entries[i]!.2).entries))).2 < (u.entries.length - i) := by
  sorry

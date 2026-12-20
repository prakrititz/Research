/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case right
m1 m2 u : Map ℤ ℤ
es : List (ℤ × ℤ)
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
h4 : es = u.entries.mergeSort fun a b => decide (a.1 ≤ b.1)
⊢ ∀ (k : ℤ), find? { entries := u.entries.mergeSort fun a b => decide (a.1 ≤ b.1) } k = find? u k
-/
theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (u : Map Int Int) (es : List (Int × Int)) (h_precond : update_map_precond m1 m2) (h1 : (u = (m2.entries.foldl (fun acc p => insert acc p.1 p.2) m1))) (h4 : (es = (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))))) :
    (fun (es : List (Int × Int)) => (List.Pairwise (fun a b => a.1 ≤ b.1) es) ∧ (∀ (k : Int), (find? (Map.mk es) k) = (find? u k))) (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1))) := by
  sorry

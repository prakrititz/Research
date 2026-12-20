/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case right.left
m1 m2 u : Map ℤ ℤ
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
⊢ (m2.entries.all fun x =>
      decide (find? { entries := u.entries.mergeSort fun a b => decide (a.1 ≤ b.1) } x.1 = some x.2)) =
    true

case right.right.left
m1 m2 u : Map ℤ ℤ
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
⊢ (m1.entries.all fun x =>
      match find? m2 x.1 with
      | some val => true
      | none => decide (find? { entries := u.entries.mergeSort fun a b => decide (a.1 ≤ b.1) } x.1 = some x.2)) =
    true

case right.right.right
m1 m2 u : Map ℤ ℤ
h_precond : update_map_precond m1 m2
h1 : u = List.foldl (fun acc p => _root_.insert acc p.1 p.2) m1 m2.entries
⊢ ({ entries := u.entries.mergeSort fun a b => decide (a.1 ≤ b.1) }.entries.all fun x =>
      match find? m1 x.1 with
      | some v =>
        match find? m2 x.1 with
        | some v' => decide (x.2 = v')
        | none => decide (x.2 = v)
      | none => decide (find? m2 x.1 = some x.2)) =
    true
-/
theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (u : Map Int Int) (h_precond : update_map_precond m1 m2) (h1 : (u = (m2.entries.foldl (fun acc p => insert acc p.1 p.2) m1))) :
    update_map_postcond m1 m2 (Map.mk (u.entries.mergeSort (fun a b => decide (a.1 ≤ b.1)))) h_precond := by
  sorry

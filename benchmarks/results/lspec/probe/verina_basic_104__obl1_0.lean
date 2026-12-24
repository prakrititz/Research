/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case right.left
m1 m2 : Map ℤ ℤ
h_precond : update_map_precond m1 m2
⊢ (m2.entries.all fun x =>
      decide
        (find?
            {
              entries :=
                (List.filter (fun p => !m2.entries.any fun q => q.1 == p.1) m1.entries ++ m2.entries).mergeSort
                  fun a b => decide (a.1 ≤ b.1) }
            x.1 =
          some x.2)) =
    true

case right.right.left
m1 m2 : Map ℤ ℤ
h_precond : update_map_precond m1 m2
⊢ (m1.entries.all fun x =>
      match find? m2 x.1 with
      | some val => true
      | none =>
        decide
          (find?
              {
                entries :=
                  (List.filter (fun p => !m2.entries.any fun q => q.1 == p.1) m1.entries ++ m2.entries).mergeSort
                    fun a b => decide (a.1 ≤ b.1) }
              x.1 =
            some x.2)) =
    true

case right.right.right
m1 m2 : Map ℤ ℤ
h_precond : update_map_precond m1 m2
⊢ ({
            entries :=
              (List.filter (fun p => !m2.entries.any fun q => q.1 == p.1) m1.entries ++ m2.entries).mergeSort fun a b =>
                decide (a.1 ≤ b.1) }.entries.all
      fun x =>
      match find? m1 x.1 with
      | some v =>
        match find? m2 x.1 with
        | some v' => decide (x.2 = v')
        | none => decide (x.2 = v)
      | none => decide (find? m2 x.1 = some x.2)) =
    true
-/
theorem probe (m1 : Map Int Int) (m2 : Map Int Int) (h_precond : update_map_precond m1 m2) :
    update_map_postcond m1 m2 (Map.mk (((m1.entries.filter (fun p => !(m2.entries.any (fun q => q.1 == p.1)))) ++ m2.entries).mergeSort (fun a b => decide (a.1 ≤ b.1)))) h_precond := by
  sorry

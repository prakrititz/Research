/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case left
lst : List ℤ
i : ℕ
seen : List ℤ
ans : Option ℤ
d : ℤ
h_precond : firstDuplicate_precond lst
h1i :
  i ≤ lst.length ∧
    seen = List.take i lst ∧
      (ans = none → seen.Nodup) ∧
        ∀ (x : ℤ),
          ans = some x →
            List.count x lst > 1 ∧
              secondOccIdx lst x < i ∧
                (lst.all fun y => decide (List.count y lst = 1 ∨ secondOccIdx lst x ≤ secondOccIdx lst y)) = true
h1g : i < lst.length ∧ ans = none
h2 : lst[i]! ∈ seen
h5 : d = lst[i]!
⊢ List.count lst[i]! lst > 1

case right.left
lst : List ℤ
i : ℕ
seen : List ℤ
ans : Option ℤ
d : ℤ
h_precond : firstDuplicate_precond lst
h1i :
  i ≤ lst.length ∧
    seen = List.take i lst ∧
      (ans = none → seen.Nodup) ∧
        ∀ (x : ℤ),
          ans = some x →
            List.count x lst > 1 ∧
              secondOccIdx lst x < i ∧
                (lst.all fun y => decide (List.count y lst = 1 ∨ secondOccIdx lst x ≤ secondOccIdx lst y)) = true
h1g : i < lst.length ∧ ans = none
h2 : lst[i]! ∈ seen
h5 : d = lst[i]!
⊢ secondOccIdx lst lst[i]! < i + 1

case right.right
lst : List ℤ
i : ℕ
seen : List ℤ
ans : Option ℤ
d : ℤ
h_precond : firstDuplicate_precond lst
h1i :
  i ≤ lst.length ∧
    seen = List.take i lst ∧
      (ans = none → seen.Nodup) ∧
        ∀ (x : ℤ),
          ans = some x →
            List.count x lst > 1 ∧
              secondOccIdx lst x < i ∧
                (lst.all fun y => decide (List.count y lst = 1 ∨ secondOccIdx lst x ≤ secondOccIdx lst y)) = true
h1g : i < lst.length ∧ ans = none
h2 : lst[i]! ∈ seen
h5 : d = lst[i]!
⊢ (lst.all fun y => decide (List.count y lst = 1 ∨ secondOccIdx lst lst[i]! ≤ secondOccIdx lst y)) = true
-/
theorem probe (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (d : Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) (h2 : (lst[i]! ∈ seen)) (h5 : (d = lst[i]!)) :
    (fun (x : Int) => ((lst.count x) > 1) ∧ (((secondOccIdx lst x) < (i + 1)) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))) (lst[i]!) := by
  sorry

/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case left.right.right.left
lst : List ℤ
i : ℕ
seen : List ℤ
ans : Option ℤ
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
⊢ (if lst[i]! ∈ seen then some lst[i]! else none) = none → (List.take (i + 1) lst).Nodup

case left.right.right.right
lst : List ℤ
i : ℕ
seen : List ℤ
ans : Option ℤ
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
⊢ ∀ (x : ℤ),
    (if lst[i]! ∈ seen then some lst[i]! else none) = some x →
      List.count x lst > 1 ∧
        secondOccIdx lst x < i + 1 ∧
          (lst.all fun y => decide (List.count y lst = 1 ∨ secondOccIdx lst x ≤ secondOccIdx lst y)) = true
-/
theorem probe (lst : List Int) (i : Nat) (seen : List Int) (ans : Option Int) (h_precond : firstDuplicate_precond lst) (h1i : ((i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y))))))))))) (h1g : ((i < lst.length) ∧ (ans = none))) :
    (fun (i : Nat) (seen : List Int) (ans : Option Int) => (i ≤ lst.length) ∧ ((seen = (lst.take i)) ∧ (((ans = none) → (List.Nodup seen)) ∧ (∀ x, (ans = (some x)) → (((lst.count x) > 1) ∧ (((secondOccIdx lst x) < i) ∧ (lst.all (fun y => ((lst.count y) = 1) ∨ ((secondOccIdx lst x) ≤ (secondOccIdx lst y)))))))))) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 ∧ (fun (i : Nat) (seen : List Int) (ans : Option Int) => lst.length - i) (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.1 (((i + 1, lst.take (i + 1), if lst[i]! ∈ seen then some lst[i]! else none))).2.2 < (lst.length - i) := by
  sorry

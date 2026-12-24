/- term: the value satisfies the postcondition under the hypotheses
UNPROVED: no tactic of the cascade closes this

unsolved:
case left
b : ℤ
e : ℕ
acc base : ℤ
k : ℕ
h_precond : fastPower_precond b e
h1i : acc * base ^ k = b ^ e
h1g : k > 0
h2 : k % 2 = 1
⊢ acc * base * (base * base) ^ (k / 2) = b ^ e
-/
theorem probe (b : Int) (e : Nat) (acc : Int) (base : Int) (k : Nat) (h_precond : fastPower_precond b e) (h1i : ((acc * (base ^ k)) = (b ^ e))) (h1g : (k > 0)) (h2 : ((k % 2) = 1)) :
    (fun (acc : Int) (base : Int) (k : Nat) => (acc * (base ^ k)) = (b ^ e)) (((acc * base, base * base, k / 2))).1 (((acc * base, base * base, k / 2))).2.1 (((acc * base, base * base, k / 2))).2.2 ∧ (fun (acc : Int) (base : Int) (k : Nat) => k) (((acc * base, base * base, k / 2))).1 (((acc * base, base * base, k / 2))).2.1 (((acc * base, base * base, k / 2))).2.2 < (k) := by
  sorry

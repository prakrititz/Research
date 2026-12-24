theorem probe (b : Int) (e : Nat) (acc : Int) (base : Int) (k : Nat) (h_precond : fastPower_precond b e) (h1i : ((acc * (base ^ k)) = (b ^ e))) (h1g : (k > 0)) (h2 : ((k % 2) = 1)) :
    (fun (acc : Int) (base : Int) (k : Nat) => (acc * (base ^ k)) = (b ^ e)) (((acc * base, base * base, k / 2))).1 (((acc * base, base * base, k / 2))).2.1 (((acc * base, base * base, k / 2))).2.2 ∧ (fun (acc : Int) (base : Int) (k : Nat) => k) (((acc * base, base * base, k / 2))).1 (((acc * base, base * base, k / 2))).2.1 (((acc * base, base * base, k / 2))).2.2 < (k) := by
  (try dsimp only)
  refine ⟨?_, by omega⟩
  obtain ⟨_q, _hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
  subst _hq
  rw [show (2 * _q + 1) / 2 = _q by omega]
  first | linear_combination h1i | (rw [← h1i]; ring)

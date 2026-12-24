namespace Refine

/-- a cube root need not be searched beyond √m + 1 -/
theorem cube_search (m : Nat) :
    (∃ k, k < m + 2 ∧ k ^ 3 = m) ↔ (List.range (Nat.sqrt m + 2)).any (fun k => decide (k ^ 3 = m)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, List.mem_range.mpr ?_, by simpa using hk⟩
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · have hkk : k * k ≤ m := by
        calc k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hpos
          _ = m := by rw [← hk]; ring
      have := Nat.le_sqrt.mpr hkk
      omega
  · rintro ⟨k, hk, hk3⟩
    have := List.mem_range.mp hk
    refine ⟨k, ?_, by simpa using hk3⟩
    have := Nat.sqrt_le_self m
    omega

/-- an exponent of 2 need not be searched beyond log₂ n (for any `f` computing powers of 2) -/
theorem pow2_search (n : Int) (f : Nat → Int) (hf : ∀ x, f x = 2 ^ x) :
    (∃ x : Nat, f x = n ∧ n > 0) ↔
      (List.range (Nat.log 2 n.toNat + 1)).any (fun x => decide (f x = n ∧ n > 0)) = true := by
  constructor
  · rintro ⟨x, hx, hn⟩
    rw [List.any_eq_true]
    refine ⟨x, List.mem_range.mpr ?_, by simpa using ⟨hx, hn⟩⟩
    rw [hf] at hx
    have h2 : ((2 ^ x : Nat) : Int) = n := by rw [← hx]; push_cast; ring
    have h3 : n.toNat = 2 ^ x := by omega
    have hl : Nat.log 2 n.toNat = x := by rw [h3]; exact Nat.log_pow (by norm_num) x
    omega
  · intro h
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
    exact ⟨x, by simpa using hx⟩

end Refine

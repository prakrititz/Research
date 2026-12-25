theorem foldl_max_sorted (l : List Nat) (h : l.Pairwise (· ≤ ·)) (hne : l ≠ []) :
    ∀ b, (∀ x ∈ l, b ≤ x) → l.foldl max b = l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    intro b hb
    rw [List.foldl_cons, show max b x = x from Nat.max_eq_right (hb x (by simp))]
    cases t with
    | nil => simp
    | cons y r =>
      have ht : y :: r ≠ [] := by simp
      rw [ih (List.pairwise_cons.mp h).2 ht x (List.pairwise_cons.mp h).1, List.getLast_cons ht]

theorem lastPrimeFactor_eq (n : Nat) (hn : n > 1) :
    (Nat.primeFactorsList n)[(Nat.primeFactorsList n).length - 1]! = (Nat.primeFactorsList n).foldl max 0 := by
  have hne : Nat.primeFactorsList n ≠ [] := by
    intro h; rw [Nat.primeFactorsList_eq_nil] at h; omega
  have hs : (Nat.primeFactorsList n).Pairwise (· ≤ ·) := by
    first | exact (Nat.primeFactorsList_sorted n).pairwise | exact Nat.primeFactorsList_sorted n | exact List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted n)
  rw [foldl_max_sorted _ hs hne 0 (fun _ _ => Nat.zero_le _), List.getLast_eq_getElem,
    getElem!_pos _ _ (by have := List.length_pos_of_ne_nil hne; omega)]

theorem probe (n : Nat) (h_precond : largestPrimeFactor_precond n) :
    largestPrimeFactor_postcond n ((Nat.primeFactorsList n)[(Nat.primeFactorsList n).length - 1]!) h_precond := by
  (try unfold largestPrimeFactor_postcond largestPrimeFactor_precond at *)
  (try casesm* _ ∧ _)
  rw [lastPrimeFactor_eq n (by omega)]
  obtain ⟨_h1, _h2, _h3⟩ := Refine.maxPrimeFactor_spec n (by omega)
  exact ⟨_h1, _h2, fun q _ hq hd => _h3 q hq hd⟩

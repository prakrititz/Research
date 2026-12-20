/-- `∑ k < m, l[k]!` is the sum of the first `m` entries -/
theorem sum_range_bang (l : List Int) (m : Nat) (hm : m ≤ l.length) :
    ∑ k ∈ Finset.range m, l[k]! = (l.take m).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih (by omega), Refine.sum_take_succ_bang l m (by omega)]

/-- a sum over `0..n` read from a rotated start `(s + j) % n` is the plain sum -/
theorem sum_range_rotate (n s : Nat) (hs : s < n) (d : Nat → Int) :
    ∑ j ∈ Finset.range n, d ((s + j) % n) = ∑ j ∈ Finset.range n, d j := by
  have h1 := Finset.sum_range_add (fun j => d ((s + j) % n)) (n - s) s
  have h2 := Finset.sum_range_add d s (n - s)
  rw [show n - s + s = n by omega] at h1
  rw [show s + (n - s) = n by omega] at h2
  rw [h1, h2]
  have hA : ∑ j ∈ Finset.range (n - s), d ((s + j) % n) = ∑ j ∈ Finset.range (n - s), d (s + j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.mod_eq_of_lt (by omega)]
  have hB : ∑ j ∈ Finset.range s, d ((s + (n - s + j)) % n) = ∑ j ∈ Finset.range s, d j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show s + (n - s + j) = n + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hA, hB]
  ring

/-- gas station: the tank after a full round from any start is `gs.sum - cs.sum` -/
theorem circuit_total (gs cs : List Int) (hn : gs.length = cs.length) (s : Nat) (hs : s < gs.length) :
    (List.range gs.length).foldl (fun t j => (t + gs[(s + j) % gs.length]!) - cs[(s + j) % gs.length]!) 0 = gs.sum - cs.sum := by
  have hfold : ∀ m, (List.range m).foldl (fun t j => (t + gs[(s + j) % gs.length]!) - cs[(s + j) % gs.length]!) 0
      = ∑ j ∈ Finset.range m, (gs[(s + j) % gs.length]! - cs[(s + j) % gs.length]!) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      ring
  rw [hfold, sum_range_rotate gs.length s hs (fun k => gs[k]! - cs[k]!), Finset.sum_sub_distrib,
    sum_range_bang gs _ le_rfl, hn, sum_range_bang cs _ le_rfl, List.take_length, ← hn, List.take_length]

/-- gas station: if the total gas is below the total cost, no start completes the circuit -/
theorem circuit_none (gs cs : List Int) (hn : gs.length = cs.length) (h0 : 0 < gs.length) (hsum : gs.sum < cs.sum) :
    (List.range gs.length).all (fun start => ¬ ((List.range gs.length).all (fun i =>
      let acc := (List.range (i + 1)).foldl (fun t j => let jdx := (start + j) % gs.length; (t + gs[jdx]!) - cs[jdx]!) 0
      acc ≥ 0))) = true := by
  rw [List.all_eq_true]
  intro st hst
  rw [List.mem_range] at hst
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, not_forall]
  refine ⟨gs.length - 1, by omega, ?_⟩
  rw [show gs.length - 1 + 1 = gs.length by omega, circuit_total gs cs hn st hst]
  simp only [decide_eq_true_eq, not_le]
  omega

theorem probe (gas : List Int) (cost : List Int) (h_precond : canCompleteCircuit_precond gas cost) (h1 : (gas.sum < cost.sum)) :
    canCompleteCircuit_postcond gas cost (-1) h_precond := by
  have _hn := h_precond.2
  have _h0 := h_precond.1
  have _hc := circuit_none gas cost _hn _h0 h1
  unfold canCompleteCircuit_postcond
  refine ⟨by norm_num, fun _ => _hc, fun h => by norm_num at h⟩

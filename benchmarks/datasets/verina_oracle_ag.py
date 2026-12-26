r"""Hand-written derivations for Verina tasks, batch AG (2026-12-25): no brute force. Six tasks whose earlier
derivations searched or looped up to the input value now use Nat.Prime, closed forms (basic_43: by
Refine.sum_odd_fourth_dvd), or an exponent search bounded by Nat.log.
Loaded last, so these replace the earlier entries."""

ORACLES_MORE = {
    'verina_advanced_14': {'law': 'term',
 'expr': '(List.range (Nat.log 4 n + 1)).any (fun m => decide (n = 4 ^ m))',
 'children': [],
 'lemmas': [{'name': 'pow4_iff',
             'statement': '∀ (n : Nat), (∃ m : Nat, n = 4 ^ m) ↔ (List.range (Nat.log 4 n + 1)).any (fun m => decide '
                          '(n = 4 ^ m)) = true',
             'proof': 'by intro n\n'
                      '  constructor\n'
                      '  · rintro ⟨m, hm⟩\n'
                      '    rw [List.any_eq_true]\n'
                      '    have hl : Nat.log 4 n = m := by rw [hm]; exact Nat.log_pow (by norm_num) m\n'
                      '    refine ⟨m, List.mem_range.mpr (by omega), by simpa using hm⟩\n'
                      '  · intro h\n'
                      '    obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h\n'
                      '    exact ⟨m, by simpa using hm⟩'},
            {'name': 'pow4_ok',
             'statement': '∀ (n : Nat) (h : ifPowerOfFour_precond n), ifPowerOfFour_postcond n ((List.range (Nat.log '
                          '4 n + 1)).any (fun m => decide (n = 4 ^ m))) h',
             'proof': 'by intro n h\n  unfold ifPowerOfFour_postcond\n  exact (pow4_iff n).symm'}]},
    'verina_advanced_23': {'law': 'term',
 'expr': '(List.range (Nat.log 2 n.toNat + 1)).any (fun x => decide (_root_.pow 2 x = n ∧ n > 0))',
 'children': [],
 'lemmas': [{'name': 'pow2_iff',
             'statement': '∀ (n : Int), (∃ x : Nat, _root_.pow 2 x = n ∧ n > 0) ↔ (List.range (Nat.log 2 n.toNat + '
                          '1)).any (fun x => decide (_root_.pow 2 x = n ∧ n > 0)) = true',
             'proof': 'by intro n\n'
                      '  have hp : ∀ x : Nat, _root_.pow 2 x = (2 : Int) ^ x := by\n'
                      '    intro x\n'
                      '    induction x with\n'
                      '    | zero => simp [_root_.pow]\n'
                      '    | succ k ih => simp [_root_.pow, ih, pow_succ]; ring\n'
                      '  constructor\n'
                      '  · rintro ⟨x, hx, hn⟩\n'
                      '    rw [List.any_eq_true]\n'
                      '    refine ⟨x, List.mem_range.mpr ?_, by simpa using ⟨hx, hn⟩⟩\n'
                      '    rw [hp] at hx\n'
                      '    have h2 : ((2 ^ x : Nat) : Int) = n := by rw [← hx]; push_cast; ring\n'
                      '    have h3 : n.toNat = 2 ^ x := by omega\n'
                      '    have hl : Nat.log 2 n.toNat = x := by rw [h3]; exact Nat.log_pow (by norm_num) x\n'
                      '    omega\n'
                      '  · intro h\n'
                      '    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h\n'
                      '    exact ⟨x, by simpa using hx⟩'},
            {'name': 'pow2_ok',
             'statement': '∀ (n : Int) (h : isPowerOfTwo_precond n), isPowerOfTwo_postcond n ((List.range (Nat.log 2 '
                          'n.toNat + 1)).any (fun x => decide (_root_.pow 2 x = n ∧ n > 0))) h',
             'proof': 'by intro n h\n'
                      '  unfold isPowerOfTwo_postcond\n'
                      '  split_ifs with hb\n'
                      '  · exact (pow2_iff n).mpr hb\n'
                      '  · intro hex; exact hb ((pow2_iff n).mp hex)'}]},
    'verina_basic_28': {'law': 'term', 'expr': 'decide (Nat.Prime n)', 'children': []},
    'verina_basic_53': {'law': 'term', 'expr': 'N * (N + 1) / 2', 'children': []},
    'verina_basic_7': {'law': 'term', 'expr': 'n * (2 * n - 1) * (2 * n + 1) / 3', 'children': []},
    'verina_basic_43': {'law': 'term',
                        'expr': 'n * (2 * n + 1) * (7 + 24 * n ^ 3 - 12 * n ^ 2 - 14 * n) / 15',
                        'children': []},
}

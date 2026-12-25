r"""Hand-written derivations for HumanEval, batch C (2026-12-25): no brute force. Eleven tasks whose earlier derivations
searched every candidate (all numbers up to the input, every 10^n number, every grid walk) now compute the answer
directly: Nat.Prime / Nat.minFac / Nat.primeFactorsList, repeated squaring (Refine.powMod), closed forms, a bounded
exponent search up to log2, and the lexicographic minimum walk (Refine.lexMinWalk). Each is proved by a library lemma
in lemmas.py; strict gold verifies them. Loaded last, so these replace the earlier entries (kept there for the record)."""

ORACLES_MORE = {
    'he_024_largest_divisor': {'law': 'term', 'expr': 'n / Nat.minFac n', 'children': []},
    'he_031_is_prime': {'law': 'term', 'expr': 'decide (Nat.Prime n)', 'children': []},
    'he_049_modp': {'law': 'term', 'expr': 'Refine.powMod 2 n p', 'children': []},
    'he_059_largest_prime_factor': {'law': 'term', 'expr': '(Nat.primeFactorsList n).foldl max 0', 'children': []},
    'he_060_sum_to_n': {'law': 'term', 'expr': 'n * (n + 1) / 2', 'children': []},
    'he_075_is_multiply_prime': {'law': 'term', 'expr': 'decide ((Nat.primeFactorsList a).length = 3)', 'children': []},
    'he_076_is_simple_power': {'law': 'term',
 'expr': 'decide (x = 1) || (List.range (Nat.log 2 x.natAbs + 3)).any (fun k => decide (1 ≤ k ∧ n ^ k = x))',
 'children': []},
    'he_077_iscube': {'law': 'term',
 'expr': '(List.range (Nat.sqrt a.natAbs + 2)).any (fun k => decide (k ^ 3 = a.natAbs))',
 'children': [],
 'lemmas': [{'name': 'cube_iff',
             'statement': '∀ (a : Int), (∃ k, k < a.natAbs + 2 ∧ k ^ 3 = a.natAbs) ↔ (List.range (Nat.sqrt a.natAbs '
                          '+ 2)).any (fun k => decide (k ^ 3 = a.natAbs)) = true',
             'proof': 'by intro a\n'
                      '  rw [List.any_eq_true]\n'
                      '  constructor\n'
                      '  · rintro ⟨k, _, hk⟩\n'
                      '    refine ⟨k, List.mem_range.mpr ?_, by simpa using hk⟩\n'
                      '    rcases Nat.eq_zero_or_pos k with h0 | hpos\n'
                      '    · omega\n'
                      '    · have hkk : k * k ≤ a.natAbs := by\n'
                      '        calc k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hpos\n'
                      '          _ = a.natAbs := by rw [← hk]; ring\n'
                      '      have := Nat.le_sqrt.mpr hkk\n'
                      '      omega\n'
                      '  · rintro ⟨k, hk, hk3⟩\n'
                      '    have := List.mem_range.mp hk\n'
                      '    refine ⟨k, ?_, by simpa using hk3⟩\n'
                      '    have := Nat.sqrt_le_self a.natAbs\n'
                      '    omega'},
            {'name': 'cube_ok',
             'statement': '∀ (a : Int) (h : iscube_precond a), iscube_postcond a ((List.range (Nat.sqrt a.natAbs + '
                          '2)).any (fun k => decide (k ^ 3 = a.natAbs))) h',
             'proof': 'by intro a h\n  unfold iscube_postcond\n  exact (cube_iff a).symm'}]},
    'he_083_starts_one_ends': {'law': 'term', 'expr': 'if n = 1 then 1 else 18 * 10 ^ (n - 2)', 'children': []},
    'he_129_min_path': {'law': 'term',
 'expr': 'Refine.lexMinWalk (gridCells grid.length) (stepsFrom grid.length) (cellAt grid) k',
 'children': []},
    'he_150_x_or_y': {'law': 'bind',
 'var': 'p',
 'type': 'Bool',
 'prop': 'p = true ↔ primeSpec n',
 'children': [{'law': 'term', 'expr': 'decide (Nat.Prime n)', 'children': []},
              {'law': 'cases',
               'cond': 'p = true',
               'children': [{'law': 'term', 'expr': 'x', 'children': []},
                            {'law': 'term', 'expr': 'y', 'children': []}]}]},
}

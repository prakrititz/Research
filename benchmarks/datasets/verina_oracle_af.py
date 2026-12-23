r"""Hand-written derivations for Verina tasks, batch AF (2026-12-24): the efficient programs for the eleven tasks whose
specification is "the best over every subsequence" (longest increasing subsequence ×7, longest common subsequence ×3,
maximum product of a nonempty subsequence ×1).

Their earlier derivations (batches I and M) restated the specification as the program: proved at once, but 2^n steps
(useless past ~25 elements). Here each program is one call of the library's polynomial algorithm (``lemmas.py``:
``Refine.lisLength`` n², ``Refine.lcs`` n·m, ``Refine.maxProduct`` n), each proved correct by induction; the engine's
``efficient_tactics`` proves the task's own postcondition from that proof. No helper lemmas: the strict setting.
Loaded last, so these replace the batch I/M entries (kept there for the record)."""
from benchmarks.datasets.derivation_dsl import term

ORACLES_MORE = {
    "verina_advanced_2": term("((Refine.lcs a.toList b.toList).length : Int)"),
    "verina_advanced_3": term("((Refine.lcs a.toList b.toList).length : Int)"),
    "verina_advanced_4": term("((Refine.lisLength a.toList : Nat) : Int)"),
    "verina_advanced_24": term("((Refine.lisLength nums : Nat) : Int)"),
    "verina_advanced_25": term("Refine.lisLength nums"),
    "verina_advanced_27": term("String.mk (Refine.lcs s1.toList s2.toList)"),
    "verina_advanced_31": term("Refine.lisLength xs"),
    "verina_advanced_32": term("Refine.lisLength numbers"),
    "verina_advanced_33": term("Refine.lisLength nums"),
    "verina_advanced_34": term("((Refine.lisLength nums : Nat) : Int)"),
    "verina_advanced_43": term("Refine.maxProduct nums"),
}

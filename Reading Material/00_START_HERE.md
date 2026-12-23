# START HERE

Background reading for the project, written for a newcomer to formal methods. For the current state, results and what
to do next, read [`../HANDOFF.md`](../HANDOFF.md) first; for how a run works, `29_LSpec_Workflow.md`.

## The project in four lines

- LLMs write code that *looks* right; this project makes them write code that is *proved* right, following
  **Refine4LLM** (Dr. Hou's paper): refinement calculus, the model picks laws, a prover checks every step.
- Our version runs on **Lean 4 + Mathlib** only. The model writes each step in **L_spec**, a Python-like language
  translated to Lean; it never writes proofs.
- Benchmarks: HumanEval (164, our own Lean specs) and Verina (177).
- Results on 2026-12-23: HumanEval 162/164, Verina 173/177 verified (see `../HANDOFF.md` §2).

## Reading order

| # | File | What you get |
|---|---|---|
| 1 | `29_LSpec_Workflow.md` | **The current workflow**: L_spec, the laws, feedback, how a task is judged |
| 2 | `11_The_Paper_Explained.md` | Refine4LLM in plain language, with every number from it |
| 3 | `08a_Refinement_Calculus_Explained.md` | The refinement laws, from zero |
| 4 | `23_Lean_Core_Design.md` | How refinement works when Lean is the only prover (a goal is a subtype, a derivation is a term) |
| 5 | `24_Lean_Spec_Library.md` | How the Lean specifications are written and checked |
| 6 | `16_Datasets_and_Reproduction.md` | HumanEval and EvalPlus: what can and cannot be reproduced from the paper |
| 7 | `05_Lean_Primer.md` | Lean 4 from zero |
| — | `02_Formal_Methods_Primer.md` | What "provably correct" means (specs, Hoare logic, invariants) |
| — | `03_Theorem_Provers_Landscape.md` | Z3 vs Coq vs Lean vs Isabelle vs Dafny |
| — | `04_Coq_Primer.md`, `15_Coq_and_Lean_Backends.md` | Coq from zero; the Coq/Lean certification backends still in the code |
| — | `09_Glossary.md` | Every term, in plain English |

Some background files predate the Lean-only design (October 2026) and still mention Z3 as the search prover: the
concepts hold, the pipeline details do not.

## Archive

`archive/` keeps dated notes that the project has moved past: the October big-picture and code tour (Z3 era), the
issue list and the gap analysis against the paper, the Lean plan's progress log, design notes, talk notes and the
2026-10-20 meeting report, and the questions drafted for Dr. Hou. They are kept for the record (and for the paper's
history of the prover), not as a description of today's code.

## Honesty note

These documents were written by an AI. Code facts were checked against the repo when written; raw results live in
`benchmarks/results/`.

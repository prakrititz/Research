> **Branches.** `main` is the current Lean workflow only (Lean engine, Verina + HumanEval behind one interface, hand-written derivations, `exports/`). `archive` keeps everything older exactly as it was: Z3/Coq-era results, gpt-oss runs and logs, study folders and reliability scripts.

# FormalLLM

**DISCLAIMER: This project is not an original work. It is a completely personal, independent implementation of the architecture described in the paper "Automated Program Refinement: Guide and Verify Code Large Language Model with Refinement Calculus" (Refine4LLM).** 

All core theoretical concepts, refinement laws, the $L_{spec}$ specification language, and the verification loop architectures are derived entirely from the original authors' research.

## Overview
FormalLLM is an implementation of a neuro-symbolic refinement engine. It mathematically bridges the gap between Large Language Models (LLMs) and formal methods (Refinement Calculus) to generate provably correct code. 

Instead of relying on an LLM to generate an entire correct program at once, FormalLLM breaks the problem down into a tree of smaller, mathematically verifiable sub-specifications.

## Architecture

```mermaid
flowchart TD

subgraph group_front["Specification Front End"]
  node_parser["L_spec parser<br/>Lark parser<br/>[parser.py]"]
  node_grammar["L_spec grammar<br/>Lark grammar<br/>[grammar.lark]"]
  node_spec_ast["Specification AST<br/>formula model<br/>[ast.py]"]
end

subgraph group_refinement["Refinement Core"]
  node_engine["Refinement engine<br/>orchestrator<br/>[engine.py]"]
  node_refinement_graph["Refinement graph<br/>search state<br/>[graph.py]"]
  node_frame["Refinement frames<br/>context state<br/>[frame.py]"]
  node_laws["Refinement laws<br/>law registry<br/>[registry.py]"]
end

subgraph group_guidance["LLM Control"]
  node_agent["Refinement agent<br/>control loop<br/>[refiner.py]"]
  node_provider["LLM provider<br/>model abstraction<br/>[provider.py]"]
  node_response_parser["LLM response parser<br/>structured output<br/>[parser.py]"]
end

subgraph group_validation["Verification &amp; Execution"]
  node_proof_obligations["Proof obligations<br/>verification model"]
  node_z3_translator["Z3 translator<br/>formula lowering<br/>[z3_translator.py]"]
  node_z3_backend{{"Z3 backend<br/>theorem prover<br/>[z3_backend.py]"}}
  node_program_ast["Program AST<br/>LPL model<br/>[ast.py]"]
  node_python_lowering["Python lowering<br/>code generator<br/>[to_python.py]"]
  node_runner["Generated-code runner<br/>execution boundary<br/>[runner.py]"]
  node_trace["Trace serializer<br/>run records<br/>[serializer.py]"]
end

subgraph group_experiments["Entrypoints &amp; Benchmarks"]
  node_main["Interactive entrypoint<br/>Python CLI<br/>[main.py]"]
  node_benchmark["Benchmark harness<br/>Python runner<br/>[benchmark.py]"]
  node_bench_run["Benchmark launcher<br/>Python runner<br/>[run_bench.py]"]
end

node_main -->|"accepts specifications"| node_parser
node_main -->|"starts refinement"| node_agent
node_benchmark -->|"runs cases"| node_agent
node_bench_run -->|"launches"| node_benchmark
node_grammar -->|"defines syntax"| node_parser
node_parser -->|"builds"| node_spec_ast
node_agent -->|"requests law choice"| node_provider
node_provider -->|"returns response"| node_response_parser
node_response_parser -->|"selected law and parameters"| node_engine
node_spec_ast -->|"refines"| node_engine
node_engine -->|"updates search state"| node_refinement_graph
node_engine -->|"propagates context"| node_frame
node_engine -->|"applies"| node_laws
node_laws -->|"generates"| node_proof_obligations
node_laws -->|"constructs"| node_program_ast
node_proof_obligations -->|"contains formulas"| node_z3_translator
node_z3_translator -->|"submits formulas"| node_z3_backend
node_z3_backend -->|"gates transitions"| node_engine
node_z3_backend -.->|"failure feedback"| node_agent
node_program_ast -->|"lowers"| node_python_lowering
node_python_lowering -->|"generated Python"| node_runner
node_engine -->|"serializes activity"| node_trace
node_runner -->|"serializes execution results"| node_trace
node_trace -->|"benchmark records"| node_benchmark

click node_main "https://github.com/prakrititz/symbolic_llm/blob/main/main.py"
click node_benchmark "https://github.com/prakrititz/symbolic_llm/blob/main/benchmark.py"
click node_bench_run "https://github.com/prakrititz/symbolic_llm/blob/main/benchmarks/run_bench.py"
click node_parser "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lspec/parser.py"
click node_grammar "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lspec/grammar.lark"
click node_spec_ast "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lspec/ast.py"
click node_agent "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/agent/refiner.py"
click node_provider "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/llm/provider.py"
click node_response_parser "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/llm/parser.py"
click node_engine "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/refinement/engine.py"
click node_refinement_graph "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/refinement/graph/graph.py"
click node_frame "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/refinement/frame.py"
click node_laws "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/refinement/laws/registry.py"
click node_proof_obligations "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/verification/proof_obligations.py"
click node_z3_translator "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lspec/z3_translator.py"
click node_z3_backend "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/verification/z3_backend.py"
click node_program_ast "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lpl/ast.py"
click node_python_lowering "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/lpl/to_python.py"
click node_runner "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/execution/runner.py"
click node_trace "https://github.com/prakrititz/symbolic_llm/blob/main/FormalLLM/trace/serializer.py"

classDef toneNeutral fill:#f8fafc,stroke:#334155,stroke-width:1.5px,color:#0f172a
classDef toneBlue fill:#dbeafe,stroke:#2563eb,stroke-width:1.5px,color:#172554
classDef toneAmber fill:#fef3c7,stroke:#d97706,stroke-width:1.5px,color:#78350f
classDef toneMint fill:#dcfce7,stroke:#16a34a,stroke-width:1.5px,color:#14532d
classDef toneRose fill:#ffe4e6,stroke:#e11d48,stroke-width:1.5px,color:#881337
classDef toneIndigo fill:#e0e7ff,stroke:#4f46e5,stroke-width:1.5px,color:#312e81
classDef toneTeal fill:#ccfbf1,stroke:#0f766e,stroke-width:1.5px,color:#134e4a
class node_parser,node_grammar,node_spec_ast toneBlue
class node_engine,node_refinement_graph,node_frame,node_laws toneAmber
class node_agent,node_provider,node_response_parser toneMint
class node_proof_obligations,node_z3_translator,node_z3_backend,node_program_ast,node_python_lowering,node_runner,node_trace toneRose
class node_main,node_benchmark,node_bench_run toneIndigo
```

1. **L_spec Parser**: A Lark-based grammar parser that converts textual mathematical preconditions and postconditions into an Abstract Syntax Tree (AST).
2. **Refinement Calculus Engine**:
   - Implements strict refinement laws (Assignment, Sequential Composition, Alternation, Iteration, and Skip).
   - Handles capture-avoidant substitution (alpha-renaming) for quantified variables during refinement steps.
3. **Z3 Verification Backend**: Translates the AST's proof obligations into `z3-solver` constraints. It provides deterministic feedback (`PROVED`, `FAILED` with counterexamples, or `UNKNOWN`).
4. **LLM-Guided Automated Refiner**:
   - An intelligent agent loop that dynamically prompts an LLM with the current refinement state.
   - Evaluates the LLM's chosen law and parameters.
   - Implements a **Counterexample-Guided Feedback Loop** (feeding Z3 failures back into the LLM prompt).
   - Features a robust recursive backtracking/fallback mechanism if the LLM leads the refinement down an unprovable path.

## Lean-native core (`FormalLLM/lean/`)
A second engine that keeps the method but uses Lean 4 as its only prover (decided after the 2026-10-06 meeting; the Z3 engine above is untouched). A task is written in [Verina](https://github.com/sunblaze-ucb/verina)'s format (a Lean precondition and postcondition); a *goal* is the subtype `{ ρ : T // post ρ }`; the four laws `term`, `cases`, `bind`, `loop` build a Lean term of that type, so Lean checks the whole derivation and the result is a program together with a proof that it meets the specification.

```python
with LeanSession() as lean:
    derivation = Derivation(LeanTask.from_dir("benchmarks/datasets/lean_specs/he_060_sum_to_n"), lean)
    derivation.apply_tree(ORACLES["he_060_sum_to_n"])      # or step by step: derivation.apply(goal_id, Loop(...)) / LeanAgent(provider).solve(...)
    print(derivation.certify())                            # compiles, no sorryAx in #print axioms, passes the task's tests
```
Pieces: `session.py` (managed Lean REPL), `task.py`, `laws.py`, `engine.py`, `lemmas.py` (proved list lemmas for the tactic cascade), `agent.py` (model-driven loop with Lean's feedback). `benchmarks/datasets/lean_specs.py` holds 37 HumanEval problems and 5 classic algorithms (among them the paper's square-root example) specified in Lean, validated against HumanEval/EvalPlus data and hand-written tests; `lean_oracle.py` has a hand-written derivation for 36 of them, `verina_oracle.py` for 19 of Verina's own tasks. Design and results: `Reading Material/22`–`24`. Tests: `FormalLLM/tests/test_lean_core.py`, `test_lean_agent.py`, `test_lean_specs.py`.

## L_spec on the Lean prover (`FormalLLM/dsl/`, `FormalLLM/lean/lspec_agent.py`)
The model reads goals and writes steps in **L_spec**, a Python-like surface whose meaning is Lean's; it never writes a
proof. A translator turns each step into Lean (with conversions inserted only when Lean refuses a step for a
Python-vs-Lean distinction), the Lean engine proves the obligations, and refusals come back in L_spec, with a run of the
loop that names the part of the invariant that breaks. The translation is itself checked by Lean on every hand-written
derivation (715/715 steps, 341/341 derivations, 799/799 definitions unchanged in meaning). A task counts as solved when
its Lean file compiles in a fresh process with standard axioms only, the dataset's own statement, and all tests true.

```bash
python benchmarks/lspec_run.py --dataset humaneval --model gold --limit 20 --attempts 1 --retractions 0   # no model
python benchmarks/lspec_run.py --dataset humaneval --model remote:gpt-oss-120b --workflow split --examples 2
python benchmarks/remote_check.py                                                                         # server up?
```
Switches for the ablation: `--workflow joint|split`, `--no-repair`, `--examples k`, `--samples n`, `--max-binds k`,
`--lemmas` (helper lemmas, gold check only). Full guide: [`Reading Material/29`](Reading%20Material/29_LSpec_Workflow.md).

## Results (L_spec on Lean, state on 2026-12-24)
A task counts only if its Lean file (program + proof against the dataset's own specification) compiles in a fresh
process with standard axioms only (propext, Classical.choice, Quot.sound) and passes the dataset's tests. The model
never writes a proof.

| | HumanEval (164) | Verina (177) |
|---|---|---|
| Plain call, GPT-5.4 mini (tests only, no proof) | 122 | 147 (too high: the prompt showed reference helpers on 39 tasks) |
| Plain call, GPT-5.4 (tests only, no proof) | 149 | 158 (helpers hidden, fair) |
| Refine4LLM (paper: instruction-tuned GPT-4, Coq, own specs) | 150 | – |
| **L_spec joint, GPT-5.4 alone, one live pass on one framework (F5 = 8e87229; 2026-12-29/31, USD 5.54): headline number** | **153** | – |
| L_spec joint, other models, same single pass on F5 | gpt-4.1 alone **145** (USD 5.78); mini alone **147** (USD 1.81); mini → GPT-5.4 on its 15 failures 156 (USD 3.49) | – |
| L_spec joint, GPT-5.4 alone, its own solves over all its runs | 156 (154 live + 2 replays; outside the F5 pass it only ran on a few hard tasks) | – |
| L_spec joint, gpt-4.1-2025-04-14 alone (GPT-4 stand-in, no tuning; 2026-12-26 to 29, USD 25.35) | **157**: 153 live solves (union over frameworks F1–F5, only failures re-run) + 4 saved answers that the improved prover (F6 = 42acf9c) now proves (he_009, 020, 038, 132; no new model calls); best single pass 145 (F5) | – |
| L_spec joint, GPT-5.4 mini alone, union over runs | 151 (of the 159 tasks with a Lean spec then; 147 live + 4 replays) | 151 without task-specific lemmas, 153 with |
| L_spec joint, ladder, union over runs (mini first, GPT-5.4 only on its failures; Verina also gpt-oss-120b) | 162 (152 live + 10 replays) | **173** |
| Strict gold (our hand-written derivations, no model; measured 2026-12-24) | 162 of 162 (he_087 first passed 2026-12-24) | 177 of 177, no task-specific lemmas |

- **How the 162 was counted:** a union over runs from 2026-11-10 to 12-23 on many prover versions: 152 tasks solved in live
  runs (mini 147, GPT-5.4 5) plus 10 whose saved model replies verified only when replayed on a newer prover (mini: he_009,
  020, 087, 090; GPT-5.4: he_001, 059, 099, 111, 114, 129). Mini's 151 is 147 live + 4 replays. Live solves only, all runs to
  12-29: 160 (he_001 and he_087 have replays only). gpt-4.1's 157 is 153 live solves over F1–F5 plus 4 replays on F6. The Verina
  totals also include replays; that split has not been tallied yet.
- **HumanEval out of reach:** he_032 (floating point) and he_039 (its specification cannot be satisfied).
- **Verina left:** advanced_58, advanced_62, advanced_67, basic_27.
- **Ladder:** a task solved by a cheaper model counts as solved; only its failures go to the stronger model.
- **Task-specific lemmas** (`--fitted`, `FormalLLM/lean/fitted.py`) are reported separately where they matter.
- **Efficiency:** 11 verified Verina programs (longest increasing subsequence x7, longest common subsequence x3,
  maximum subset product x1) were brute force (2^n), copying the benchmark's own exponential specification. The Refine
  library now has polynomial algorithms for the three problems, each proved by induction to satisfy the specification;
  brute-force steps are refused. Re-run on 2026-12-24: all 11 verified again, now with the efficient algorithms. See
  `HANDOFF.md`.
- **No brute force, part 2 (2026-12-25):** a sweep with large numbers (10^9) found programs that search every value up
  to the input (primes, divisors, powers, cube roots, sums) or every candidate (he_083: all 10^n numbers; he_129: all grid
  walks). 16 gold derivations now compute directly (Nat.Prime, Nat.minFac, primeFactorsList, repeated squaring, closed
  forms, exponent search bounded by log2, a lexicographic-minimum walk), each backed by a library lemma; on such specs
  the model gets a hint and a step that searches up to an input value is refused. verina_basic_43 followed on 12-26
  (closed form, `Refine.sum_odd_fourth_dvd`). Strict gold on the final prover: 177/177, 162/162, 5/5. Checked fast with
  inputs 10^9 + 7 (10^9 = 1000^3 hides a cube-root search). GPT-5.4 mini's verified programs are now efficient on 11
  of these tasks; still brute force: our he_147 (n^3 triples) and verina_advanced_58, and mini's he_077, he_060,
  verina_basic_43, basic_53, advanced_23. Details in `HANDOFF.md` §3.
- **Comparison with Refine4LLM:** the paper names only "GPT-4" (instruct-tuned, no snapshot); the original gpt-4 is no
  longer served. Stand-in: gpt-4.1-2025-04-14, untuned, HumanEval only (the paper reports only HumanEval).
  Result: 157/164 over all runs (153 live + 4 replays on F6). One full pass on F5, the framework
  of the 147 / 156 above: 145/162.
- **Models and spend.** Every paid run had a hard `--max-usd` cap. gpt-oss-120b is self-hosted and free.
- **Details:** [`HANDOFF.md`](HANDOFF.md) §2–3. Raw results are in `benchmarks/results/lspec/run_*.jsonl`; the plain-call
  baselines in [`benchmarks/results/baseline_gpt-5.4.md`](benchmarks/results/baseline_gpt-5.4.md) and
  [`baseline_gpt-5.4-mini.md`](benchmarks/results/baseline_gpt-5.4-mini.md).

## Benchmarking
The `benchmarks/` directory contains an extensive test suite used to evaluate how well different local LLMs (like Llama 3.1, Qwen 3.5) navigate the formal refinement process.

- **Tier A**: Single terminal laws (e.g., trivially implied postconditions or direct assignments).
- **Tier B**: Structural decompositions (e.g., sequential composition or alternation).
- **Tier C**: Complex, nonlinear problems from the original paper (e.g., tight square root bounds or proper loop invariants).

To reproduce the benchmark runs:
```bash
python benchmarks/run_bench.py --configs llama3.1 qwen3.5-think --laws all
```
The results are output in JSON Lines format and can be analyzed using `benchmarks/analyse.py`.

## Quick start

One command from a specification to a program that Coq and Lean have re-checked:

```bash
export FORMALLLM_REMOTE_AUTH="user:password"        # only for the hosted model; never commit it
python main.py --case C5-sqrt-paper --config gpt-oss-120b-low --assist --certify coq lean --run N=10,e=1
```

| Want | Command |
|---|---|
| list the built-in specifications | `python main.py --list-cases` |
| measure reliability over many trials (counts + 95 % intervals) | `python benchmarks/reliability.py --config gpt-oss-120b-low --trials 100 --assist --certify coq` |
| re-derive a stored study offline, without the model | `python benchmarks/replay.py "benchmarks/results/reliability/*.jsonl" --assist --strict 0` |
| the paper's Table 7 analogue | `python benchmarks/classic.py --certify coq lean` |
| HumanEval / EvalPlus: direct baseline, formal-spec pilot | `python -m benchmarks.datasets.direct_baseline` · `python -m benchmarks.datasets.he_refine` |
| the other benchmark cases, many trials each, one table (resumable) | `python benchmarks/reliability_batch.py --trials 20` (Windows: double-click `run_other_cases.bat`) |
| re-measure integer division after the assist fix, plus the impossible-spec control | `python benchmarks/reliability_batch.py --prefix v7 --cases D1-intdiv A4-impossible` (Windows: double-click `run_v7_check.bat`) |
| the HumanEval pilot with the model (3 tries per problem) | `python -m benchmarks.datasets.he_refine --repeats 3 --assist --strict 0 --certify coq --out pilot.jsonl` (Windows: double-click `run_humaneval_pilot.bat`) |
| what the pilot can at best score: hand derivations through the engine and the real tests (no model) | `python -m benchmarks.datasets.he_oracle` |
| do the proved programs also *run* correctly? (no model) | `python benchmarks/cross_check.py "benchmarks/results/reliability/v6_*.jsonl" --random 200` |
| re-score stored HumanEval baseline answers offline | `python -m benchmarks.datasets.direct_baseline --reevaluate FILE` |

Provers: Z3 searches (fast, gives counterexamples); `--certify coq lean` re-checks every proof obligation of the finished derivation; `--backend z3+lean` lets Lean prove steps Z3 leaves undecided. The step-by-step explanation of every part, written for a newcomer, is in [`Reading Material/`](Reading%20Material/00_START_HERE.md).

## Dependencies
- Python 3.10+
- `lark` (for parsing $L_{spec}$)
- `z3-solver` (for automated theorem proving)
- `pytest` (for running the validation suites)
- optional: Rocq/Coq 9 (`coqc` on `PATH`) and Lean 4 + Mathlib (via `elan`) for certification; `evalplus` for the HumanEval experiments

## Installation & Testing

```bash
pip install -r requirements.txt
python -m pytest FormalLLM/tests/
```

The Lean-native core needs Lean 4 + Mathlib and the Lean REPL (`~/.formalllm/repl`, built from `leanprover-community/repl`; see `Reading Material/22`); its tests skip themselves when these are missing. All of them share one Lean process (about 10 s to start):

```bash
python -m pytest FormalLLM/tests/test_lean_*.py
python -m FormalLLM.lean oracle he_060_sum_to_n --source        # derive and certify one task, print the Lean file
python benchmarks/datasets/lean_specs.py validate               # the 42 specifications against HumanEval/EvalPlus data (imports Mathlib)
python benchmarks/datasets/lean_oracle.py --imports full        # all 36 hand-written derivations
```

## Citation & Attribution
This implementation studies and reproduces the mechanics of:
> **Automated Program Refinement: Guide and Verify Code Large Language Model with Refinement Calculus (Refine4LLM)**
> *(Please refer to the original publication for the full theoretical proofs, completeness guarantees, and algorithmic definitions).*

# Handoff — state on 2026-12-23

The one current handoff. Read this, then [`Reading Material/29_LSpec_Workflow.md`](Reading%20Material/29_LSpec_Workflow.md)
(how the L_spec workflow works). Standing rules are in [`CLAUDE.md`](CLAUDE.md). Older handoffs (setup history, the
Verina prover log from 2026-11-13 to 12-21, the second-PC runs) are kept in [`docs/history/`](docs/history/).

## 1. The goal

LLM-guided program refinement with Lean as the only judge. The model only chooses laws (`loop`, `cases`, `bind`,
`term`) and writes their parameters in L_spec; **it never writes proofs**. Lean proves every obligation. A task counts
as solved only when its finished Lean file compiles in a fresh process with standard axioms (propext,
Classical.choice, Quot.sound), the dataset's own statement, and all tests true.

## 2. Results (2026-12-23)

| | HumanEval (164) | Verina (177) |
|---|---|---|
| Plain call, GPT-5.4 mini (tests only) | 122 | 147 (too high: prompt showed reference helpers on 39 tasks) |
| Plain call, GPT-5.4 (tests only) | 149 | 158 helpers hidden (fair) / 163 shown |
| Refine4LLM (paper: GPT-4, Coq, own specs) | 150 | – |
| L_spec, GPT-5.4 mini alone | 151 (of the 159 it ran on) | 147 without task-specific lemmas, 149 with (13 failures not yet re-run) |
| L_spec, ladder (mini → GPT-5.4 on failures; Verina also gpt-oss-120b) | **162** = the ceiling | **173** |
| Strict gold (our hand-written derivations, no model) | 162 | 177 |

- HumanEval out of reach: he_032 (floats), he_039 (spec unsatisfiable).
- Verina left: advanced_58, advanced_62, advanced_67, basic_27. All paid-tried; the model picks a new design each run.
  Do not spend more on them without the owner's go-ahead.
- Plain-call details: [`benchmarks/results/baseline_gpt-5.4.md`](benchmarks/results/baseline_gpt-5.4.md),
  [`baseline_gpt-5.4-mini.md`](benchmarks/results/baseline_gpt-5.4-mini.md).

## 3. Running now and next (owner's order)

1. **Done 2026-12-23 (commit c372326):** GPT-5.4 mini on its 38 Verina failures on prover `e572327`
   (`mini38_1223.sh`, prof key). The USD 1.50 cap was reached after 25 tasks: 8 solved (advanced_4, 13, 49, 53, 55, 57,
   72, 75), so mini alone = 147 (149 with fitted lemmas). 13 tasks were never reached: advanced_80, basic_2, 24, 27, 33,
   34, 38, 51, 69, 89, 90, 102, 104 (about USD 0.80 more). Mini's advanced_4 program is brute force (copies the 2^n spec).
2. **Efficient specs** (Prof. Hou, 2026-12-09): some verified programs are brute force (e.g. listing every subsequence,
   2^n). Write specs toward the efficient method, prove them equivalent to the dataset's spec (induction), keep the
   dataset's spec as the judge; add a speed test on large inputs.
3. **GPT-4 on the exact current framework and the latest prover** (for a fair comparison with Refine4LLM, which used
   GPT-4). Same settings as the benchmarked runs (joint, `--examples 2 --pool cross`, no `--fitted`); state the commit
   hash before starting; needs a cap.

Other open items: the owner's own key (`../.api`) returns HTTP 401; the README still shows older numbers; 465
certificates were committed by accident (untracking them was asked, no answer yet).

## 4. Rules for runs (from the owner)

- **Escalation ladder:** every task first goes to the cheaper model; only its failures go to a stronger one. Never run
  full sets with a stronger model.
- **Never re-run solved tasks:** solved once = solved for that configuration.
- **Fix, then infer:** for a failed task, fix the prover gap first (check with a free replay of the saved replies),
  then run the model on that task alone.
- Report counts with and without task-specific (`--fitted`) lemmas. Narrow shape-keyed tactics in the engine count as
  general.
- Baselines are run once, fairly, and never tuned.
- Paid runs: only after the owner approves, with `--max-usd <cap> --paid-ok`. Keys are read only as
  `export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus)` (prof key, GPT-5.4 and now mini) or `../.api` (own key);
  never print, copy or commit them. Grep logs for `sk-` before committing.

## 5. Where things are

| what | where |
|---|---|
| Lean engine (laws, obligations, tactic cascade, shape tactics, certificate) | `FormalLLM/lean/engine.py`, `laws.py`, `session.py` |
| proved library lemmas (`Refine.*`; `NAMES` near the end) | `FormalLLM/lean/lemmas.py` |
| task-specific lemmas (only with `--fitted`) | `FormalLLM/lean/fitted.py` |
| counter-example search (small values, then a wide pass) | `FormalLLM/lean/smallscope.py`, `dynamic.py` |
| L_spec ↔ Lean translator | `FormalLLM/dsl/lspec_syntax.py`, `lean_syntax.py`, `steps.py`, `defs.py`, `ops.py` |
| feedback, hints, prompts, library facts, examples | `FormalLLM/dsl/feedback.py`, `prompts.py`, `cheatsheet.py`, `examples.py` |
| the model loop | `FormalLLM/lean/lspec_agent.py` |
| runner (whole tasks) | `benchmarks/lspec_run.py` |
| translation checks | `benchmarks/lspec_steps.py`, `lspec_equiv.py`, `lspec_specs.py` |
| fresh-process verifier | `benchmarks/verify_derivations.py` |
| hand-written derivations (gold) | `exports/all_derivations.json` (humaneval 162, classic 5, verina 177) |
| task exports (description, spec, derivation per task) | `exports/` |
| results | `benchmarks/results/lspec/` (`run_*.jsonl`, `log_*.txt`, `verified/*.lean`) |
| plain-call baselines | `benchmarks/lean_baseline.py`, `benchmarks/results/{humaneval,verina}/` |
| results deck | `../presentation/` (outside the repo; `build_deck_1223.js`) |

## 6. Common commands

```bash
# model run (paid: needs the cap), one configuration at a time
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag <tag> --max-usd <cap> --paid-ok --task-timeout 1800 --only <tasks>
# free re-check of saved replies on the current prover
python benchmarks/lspec_run.py --dataset verina --model replay-run:<run.jsonl> --workflow joint --only <tasks>
# strict gold (prover check, no model)
python benchmarks/lspec_run.py --dataset humaneval --model gold --attempts 1 --retractions 0 --only <tasks>
# translator check (all counts must stay full), first without Lean
python benchmarks/lspec_steps.py --dataset humaneval --no-lean
# unit tests (run files, not the whole suite)
python -m pytest -q FormalLLM/tests/test_lspec.py
```

## 7. Setting up a new machine

```bash
git clone -b main https://github.com/prakrititz/Research.git Symbolic_LLM_new
```
`-b main` matters: the GitHub default branch is `o3run`.

Versions: **Lean 4.34.1, Mathlib tag `v4.34.1`**, REPL `leanprover-community/repl` (commit `193cf4b`) with its
`lean-toolchain` set to `leanprover/lean4:v4.34.1`.

```bash
# 1. elan into ~/.formalllm/elan
export ELAN_HOME=~/.formalllm/elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH=$ELAN_HOME/bin:$PATH
# 2. a Lake project requiring Mathlib v4.34.1 in ~/.formalllm/lean-env-parent/lean-env
mkdir -p ~/.formalllm/lean-env-parent && cd ~/.formalllm/lean-env-parent
lake +leanprover/lean4:v4.34.1 new lean-env math
cd lean-env && echo 'leanprover/lean4:v4.34.1' > lean-toolchain
#   in lakefile.toml, the mathlib [[require]] must have:  rev = "v4.34.1"
lake update && lake exe cache get
# 3. the REPL in ~/.formalllm/repl
cd ~/.formalllm && git clone https://github.com/leanprover-community/repl && cd repl
git checkout 193cf4b && echo 'leanprover/lean4:v4.34.1' > lean-toolchain && lake build
# 4. Python 3.10+ packages
python -m pip install lark z3-solver pytest evalplus certifi
```

Other locations: `FORMALLLM_ELAN_HOME`, `FORMALLLM_LEAN_PROJECT`, `FORMALLLM_LEAN_REPL`. Knobs: `FORMALLLM_LEAN_IMPORTS`
(default `import Mathlib`), `FORMALLLM_LEAN_MAX_GB` (restart the REPL above this, default 6),
`FORMALLLM_LEAN_STANDBY=0` (no warm standby REPL; use on machines with little RAM).

Check the setup in this order: `pytest -q FormalLLM/tests/test_lspec.py`, `lspec_steps.py --dataset humaneval
--no-lean`, then `lspec_run.py --dataset humaneval --model gold --only he_002_truncate_number --attempts 1
--retractions 0` (SOLVED verified=True).

## 8. Pitfalls already hit

- One Lean-heavy job at a time (each REPL holds 4–6 GB with Mathlib).
- Any edit to `lemmas.py` invalidates the verdict cache; near-timeout gold tasks can then fail once.
- `lemmas.py` and `engine.py` are CRLF on disk; git stores LF (the warnings are harmless).
- Windows: pass `C:/...` paths to Python, not `/c/...`; read JSON files in Python (PowerShell piping adds a BOM).
- `GoldModel` answers the same step every time: use `--attempts 1 --retractions 0` for gold runs.
- The shared test fixture imports only part of Mathlib; tests that build a `Derivation` need `FULL_IMPORTS`.

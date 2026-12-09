# Baseline: GPT-5.4, no refinement (2026-12-09)

**Setup.** Identical to the GPT-5.4 mini baseline ([baseline_gpt-5.4-mini.md](baseline_gpt-5.4-mini.md)):
- one prompt per task and one attempt (pass@1);
- temperature 0.4, `reasoning_effort` low;
- same prompt and same task sets.

A task passes when the body compiles on our Lean (4.34.1) and passes every test. No proof is required.

| dataset | GPT-5.4 | GPT-5.4 mini |
|---|---|---|
| HumanEval, 163 tasks | **149/163** (91.4%), 152 compiled | 122/163 (74.8%) |
| HumanEval, the 159 L_spec tasks | **147/159** | 121/159 |
| Verina, 146 reference tasks | **133/146** (91.1%), 135 compiled | 119/146 (81.5%) |
| Verina basic | 77/83 | 71/83 |
| Verina advanced | 56/63 | 48/63 |
| Verina, the other 34 L_spec tasks (`_lspec34`) | **33/34** | 29/34 |
| **Verina, all 177 L_spec tasks** (helpers shown, like-for-like) | **163/177** | 147/177 |
| **Verina, all 177 L_spec tasks, helpers hidden on the 39** (`_noaux`) | **158/177** | not run (needs approval) |

**Per task**
- HumanEval: GPT-5.4 alone passes 29 tasks; mini alone passes 2 (he_048, he_068).
- Verina: GPT-5.4 alone passes 20 tasks; mini alone passes 6.

**Against L_spec on Verina.** L_spec joint has 156/177 proved with gpt-oss, but only 74/177 without it (gpt-oss dropped 2026-12-09, 82 tasks not yet tried with mini). That is far below plain GPT-5.4's 158/177 on tests.

**Against L_spec on HumanEval.** On the same 159 HumanEval tasks, L_spec joint with GPT-5.4 mini proves 150/159 without gpt-oss.
- Each of those is a fresh-process Lean proof against the postcondition, which is stronger than passing tests.
- Plain GPT-5.4 passes 7 tasks that L_spec does not prove: he_001, 009, 059, 099, 111, 114, 129. Mostly these are known prover gaps.

**Caveat (Verina prompt).** The Verina prompt is built from the raw `task.lean`. It shows the reference solution's `code_aux` helper functions on 39 of the 177 L_spec tasks; L_spec's prompt hides them.
- The rows above keep the leak, so they are like-for-like with mini's 2026-11-11 run.
- The 39 tasks are also run with the helpers hidden: `--strip-aux --suffix _noaux`, files `*_gpt-5.4_noaux.jsonl`.
  - GPT-5.4 passes 33/39, against 38/39 with the helpers.
  - It loses advanced_2, advanced_51, advanced_55, advanced_78 and basic_54, and gains none. So the leak is worth 5 tasks to GPT-5.4.
- The mini re-run of those 39 waits for the owner's approval.

**Cost** (prof key): $1.34 for HumanEval; $1.21 for the 146 Verina tasks; $0.32 for the other 34; $0.41 for the 39 no-helper prompts. Total $3.28.

**Files**
- Replies: `benchmarks/results/{humaneval,verina}/gen_gpt-5.4*.jsonl`
- Scores: `benchmarks/results/{humaneval,verina}/baseline_gpt-5.4*.jsonl`
- Logs: `log_gen_gpt-5.4.txt`, `log_score_gpt-5.4.txt` (both folders)

**Reproduce** (paid model calls need the cap; scoring is local Lean):
```bash
FORMALLLM_MAX_BUDGET_USD=2.5 python benchmarks/lean_baseline.py generate --dataset humaneval --config gpt-5.4 --rounds 1
python benchmarks/lean_baseline.py score --dataset humaneval --config gpt-5.4
FORMALLLM_MAX_BUDGET_USD=2 python benchmarks/lean_baseline.py generate --dataset verina --config gpt-5.4 --rounds 1
FORMALLLM_MAX_BUDGET_USD=0.6 python benchmarks/lean_baseline.py generate --dataset verina --config gpt-5.4 --rounds 1 --only <34 tasks> --suffix _lspec34
FORMALLLM_MAX_BUDGET_USD=0.8 python benchmarks/lean_baseline.py generate --dataset verina --config gpt-5.4 --rounds 1 --strip-aux --only <39 tasks> --suffix _noaux
```

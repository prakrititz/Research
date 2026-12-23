# Handoff: re-check GPT-5.4 mini's saved Verina replies on the current prover (second PC)

Asked for by the owner on 2026-12-21. **Part 1 is free**: it makes no model calls. Part 2 is paid and optional; run it
only after the owner says go.

## Why

GPT-5.4 mini alone, L_spec joint, on Verina:
- **135/177** without task-specific lemmas.
- **140/177** counting the 5 tasks it verified only in the `--fitted` run of 2026-11-29: advanced_45, advanced_76,
  advanced_79, basic_33 and basic_43.

The ladder up to GPT-5.4 reaches 173/177. Most of mini's failures were judged by an older prover. On Verina, the
escalation ladder sent each failure up to gpt-oss or GPT-5.4. After the December prover fixes, those stronger models'
saved replies were re-checked, but mini's were not, or only on the prover of 2026-12-20.

Part 1 re-checks mini's own saved replies for its 42 failures on today's prover. A task that verifies this way counts
for mini alone, because the replies are mini's. This is the same "fix the prover, then re-check" treatment GPT-5.4 got.

## 1. Set up

- The same clone and setup as [`HANDOFF_mini78.md`](HANDOFF_mini78.md) §1 (Lean 4.34.1, the REPL, Python packages).
- Then `git pull origin main`. You need commit `17134e8` or later, the prover with the 2026-12-21 fixes.
- Run nothing else Lean-heavy at the same time.

## 2. Part 1: the free re-check (no model calls, no key needed)

From the clone's root, in Git Bash:

```bash
git pull origin main
nohup bash benchmarks/results/lspec/minireplay_1221/replay.sh > /dev/null 2>&1 &
```

- **What it does:** [`sources.txt`](benchmarks/results/lspec/minireplay_1221/sources.txt) lists, for each of mini's
  42 failures, the run whose saved replies are used. For each task that is mini's original run with the most saved
  steps. There are 5 groups:

  | run whose replies are re-checked | tasks |
  |---|---|
  | `fitted_v2fit1129` (Nov 29) | 12 |
  | `mini78_1221` (today) | 14 |
  | `v2fix1123` (Nov 23) | 10 |
  | `v2new1130` (Nov 30) | 5 |
  | `v2retry2` (Nov 13) | 1 |

  Each group runs `lspec_run.py --model replay-run:<that run> --only <its tasks>` with tag `mrp1_1221` … `mrp5_1221`,
  40 minutes per task at most. Replies are fed in their saved order. The replies of the `fitted` run are re-checked
  **without** `--fitted`, so anything they prove now is a fair "no task-specific lemmas" result.
- **Time:** about 8–17 hours. It depends on how many tasks run to the time limit.
- **Interrupted?** Run the same command again. Groups whose results file already has all their tasks are skipped. A
  group that was cut off midway is redone in full.
- **Progress:** `tail -f benchmarks/results/lspec/minireplay_1221/log.txt`. It ends with two count lines and `DONE`.
- **Do not push or pull while it runs.** A `git pull --rebase --autostash` during the mini78 run replaced the results
  files on disk, and rows were lost (`HANDOFF_mini78.md` §5).

## 3. When Part 1 has finished

```bash
python benchmarks/results/lspec/minireplay_1221/count.py
git add benchmarks/results/lspec/minireplay_1221/log.txt benchmarks/results/lspec/minireplay_1221/still_failing.txt \
  benchmarks/results/lspec/run_verina_replay-run_mrp*_1221_joint.jsonl \
  benchmarks/results/lspec/verified/verina_replay-run_mrp*_1221_joint
git commit -m "GPT-5.4 mini, Verina: its saved replies for its 42 failures re-checked on prover <commit> (no model calls): N verified; mini alone M/177 without task-specific lemmas"
git push origin main
```

- `count.py` prints `replay verified N/42` and `mini alone, Verina, no task-specific lemmas: (135 + N)/177`.
- It also writes `still_failing.txt`.
- **A task counts only if its replay row says `"verified": true`:** the fresh-process check passed.
- Add only those paths. Never use `git add .`, and never commit `../.api`.
- If the `verified/...` folder name differs, use `ls benchmarks/results/lspec/verified | grep mrp` to find it.

## 4. Part 2: a new mini run on what still fails (PAID; only after the owner says go)

```bash
nohup bash benchmarks/results/lspec/minireplay_1221/rerun_paid.sh > /dev/null 2>&1 &
```

- **Model:** GPT-5.4 mini, L_spec joint, on the tasks in `still_failing.txt`.
- **Key and cap:** the owner's own key (`../.api`), hard cap **USD 1.50**. Mini costs about $0.02 per task.
- **Settings:** the same as mini's earlier Verina runs: `--examples 2 --pool cross`, no `--fitted`, 30 minutes per task.
- **Log:** `minireplay_1221/log_paid.txt`.
- **Results:** `run_verina_openai-gpt-5.4-mini_ex2cross_mini42_1222_joint.jsonl`. Commit it with the log and the
  `verified/...mini42_1222...` folder, the same way as in §3.
- **Report:** mini alone = 135 + (verified in Part 1) + (verified in Part 2), without task-specific lemmas. Also give
  the count with the 5 `--fitted`-only tasks when they are still failing here, labelled as such.

## 5. What the first PC does meanwhile

It keeps the Lean work for HumanEval (he_001, he_025, he_071) and may push prover changes to `main`. Do not pull them
during Part 1. The results must name the prover commit they ran on, and the log's first line records it.

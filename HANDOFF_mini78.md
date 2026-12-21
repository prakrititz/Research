# Handoff: GPT-5.4 mini on the 78 Verina tasks it never ran (second PC)

Approved by the owner on 2026-12-21: L_spec joint with GPT-5.4 mini on the owner's own key, hard cap **USD 5**.

**Why:** on Verina, the escalation ladder ran gpt-oss first and mini only on gpt-oss's failures. Mini never ran the 78
tasks gpt-oss solved, so there is no "mini alone on all 177" number. This run fills that gap. Mini has 76 verified on
the 99 it did run.

Run it on this PC. The first PC keeps the Lean work for GPT-5.4 on HumanEval and pushes prover changes to `main` meanwhile.

## 1. Set up (once)

Follow [`HANDOFF.md`](HANDOFF.md) §3: Lean 4.34.1, Mathlib `v4.34.1`, the REPL in `~/.formalllm/repl`.

- Clone with `-b main` into a folder named `Symbolic_LLM_new`. The GitHub default branch is not `main`.
- Install the Python packages: `python -m pip install lark z3-solver pytest evalplus certifi openai psutil`.
- Put **your own** OpenAI key in a file named `.api` in the folder **above** the clone (`<parent>/.api`, next to
  `Symbolic_LLM_new/`).
  - Never commit it.
  - Never paste it into a command; the script reads it.
- Check Lean works:
  `python benchmarks/lspec_run.py --dataset verina --model gold --only verina_basic_1 --attempts 1 --retractions 0 --tag smoke`.
  It should end with `1/1 tasks solved`. This makes no model calls and costs nothing.
- Hardware:
  - 16 GB RAM or more.
  - Run nothing else Lean-heavy at the same time: one REPL grows to 6–9 GB.

## 2. Run

From the clone's root, in Git Bash:

```bash
git pull origin main                  # the latest prover; note the commit: git rev-parse --short HEAD
bash benchmarks/results/lspec/mini78_1221.sh
```

- **The script:** [`benchmarks/results/lspec/mini78_1221.sh`](benchmarks/results/lspec/mini78_1221.sh) runs the 78
  tasks listed in [`mini78_1221_tasks.txt`](benchmarks/results/lspec/mini78_1221_tasks.txt). It uses `--examples 2
  --pool cross` and no `--fitted`, a hard cap of `--max-usd 5`, and 30 minutes per task.
- **Time:** about 4–8 hours. The fresh-process file checks run after the last task.
- **Progress:** `grep -E "verified=|file check|Cumulative" benchmarks/results/lspec/log_mini78_1221.txt | tail`
- **Expected cost:** about USD 2–4. gpt-oss solved all 78, so most should pass at the first or second reply.

**If it stops** (crash, reboot, out of memory), run the same script again. It skips tasks that already have a row in
the results file.

- The cap counts **per run of the script**. Before restarting, read the last `Cumulative Total` in the log. Lower
  `--max-usd` in the script so the total stays under USD 5.
- The file checks only happen at the end. An interrupted run must be restarted so they run.

**Do not edit** `FormalLLM/lean/lemmas.py`, `engine.py` or anything under `FormalLLM/` on this PC. Prover changes are
made on the first PC, and edits on both would conflict.

## 3. Push the results (so the first PC can pick them up)

Add **only** these paths. Never `git add .` or `git add -A`: that would sweep in old certificates, local probe files,
or the key file.

```bash
R=benchmarks/results/lspec
git add $R/run_verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint.jsonl \
        $R/log_mini78_1221.txt \
        $R/verified/verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint
git status --short          # check: only those files are staged
git commit -m "GPT-5.4 mini, Verina: L_spec joint on the 78 tasks it never ran: N/78 verified (prover at <commit>), USD x.xx"
git pull --rebase origin main
git push origin main
```

- **N** is in the last line of the log, `verina openai:gpt-5.4-mini joint: N/78 tasks solved (verified certificate)`.
- **The cost** is the last `Cumulative Total`.
- **The commit** is the one you noted before starting.
- No commit-message trailers (no `Co-Authored-By` or "Generated with" lines).
- The `pull --rebase` cannot conflict: these files are new, and the first PC only adds other files.
- **Pushing early** (optional, e.g. to share partial progress): commit and push the same three paths mid-run. Then
  push again at the end. Use `git pull --rebase --autostash` if the log changed after the commit.

## 4. On the first PC afterwards

`git pull`, then count mini's Verina total over all of its runs: its verified rows, plus the 76 from before. That gives
the "L_spec, GPT-5.4 mini alone" Verina number for the comparison table, next to plain mini 147 (inflated by the helper
leak) and plain GPT-5.4 163 (158 fair).

## 5. Interim results and how to read them (pushed mid-run, 2026-12-21)

The run is on the owner's Mac, not the second PC. It is **still running**; the files are pushed as snapshots and will be
pushed again at the end. **Prover: commit `c12287c`.**

**Snapshot (09:00 IST, 46 of 78 tasks done):**

| | count |
|---|---|
| tasks done | 46 of 78 |
| passed in the run (`CERTIFIED`) | 36 (all 23 advanced passes + 13 basic) |
| failed (`EXHAUSTED`) | 10, all advanced |
| still to run | 32 basic tasks |
| cost | about $0.58 of the $5 cap |
| model calls | 115 for the first 45 rows; 7.3 h of run time |

Failed tasks (all `verina_advanced_*`):
- **13, 24, 4, 44 and 46:** "goal 1 failed 4 times". The model's steps were refused four times.
- **49, 53, 55, 57 and 72:** "out of time". The task hit the 30-minute limit. Because the limit is only checked between
  prover steps, some ran 50–60 minutes.

**Reading `run_verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint.jsonl` (one row per task):**

| field | meaning |
|---|---|
| `outcome` | `CERTIFIED`: the REPL proved every obligation, **but the fresh-process check has not run yet**. `EXHAUSTED`: the model ran out of attempts or the task ran out of time (`detail` says which). `SOLVED` / `UNVERIFIED`: the result after the fresh-process check (see below). |
| `verified` | `true` for `CERTIFIED` rows **before** the fresh-process check; after it, the check's verdict. |
| `file_check_pending` | present while a `CERTIFIED` row still waits for its fresh-process check. |
| `file_check` | added by the check: `verified`, `exit_code`, `errors`, `axioms`, `tests_true`/`tests_expected`. |
| `calls`, `retractions`, `seconds` | model calls, retractions of earlier steps, wall time for the task. |
| `tree` / `steps` | the model's derivation, which can be replayed later with `--model replay:<this file>`. |

- **Only the fresh-process check counts.** It runs once, after the last task, with the REPL closed: `fresh-process checks
  done` and then the final line `verina openai:gpt-5.4-mini joint: N/78 tasks solved (verified certificate)` in the log.
  `N` counts rows with `outcome: SOLVED`. Until then, treat the `CERTIFIED` count as an upper bound: a certificate can
  still fail the fresh-process check (rare; Verina had one, basic_48, in v2).
- **Certificates:** `verified/verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint/<task>.lean` holds one file per
  `CERTIFIED` task. These are the files the fresh-process check compiles.
- **Interruption and resume.** The first process stopped at 08:18 when the Claude Code session that started it
  ended. It had done 34 tasks for $0.51. It was restarted at 08:52 with the same flags, detached (`nohup`), and with
  `--max-usd 4.49` so the total stays under $5. The log has a `resume ...` line at that point. The resumed process
  skipped the 34 tasks that already had rows. It also runs the fresh-process checks for **all** pending rows in the
  file, including those from before the restart. The `Cumulative Total` in the log restarts from $0 after the resume
  line: **the total cost is $0.51 + the last `Cumulative Total`.**
- **Fairness:** no `--fitted` (no task-specific lemmas), `--examples 2 --pool cross`, one model (joint). These are the
  settings of mini's earlier Verina runs, so the counts can be added.

**How to get mini's Verina total (L_spec joint, mini alone):** the 76 tasks mini verified on the 99 it ran earlier,
plus `N` from this run's final line. The two task sets do not overlap and together cover all 177. As of the snapshot
the upper bound is 76 + 36 = 112, with 32 basic tasks still to run.

**Afterwards (no model calls):** most of the 10 failures were unproved steps, not counterexamples. As was done for
GPT-5.4 (advanced_8, 12, 30), a prover fix can be followed by a replay of the saved replies, at no cost:
`--model replay:<this results file> --only <task>`. Report any task solved that way separately from `N`.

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
- **Do not push mid-run.** This lost data on 2026-12-21 (§5). When `git pull --rebase` re-applies a commit that
  contains the results file and the log, git writes them as **new files**. The running process keeps writing to the
  old ones, which no longer have a name. At the end it then reads the results file by name, sees only the rows up to
  the commit, and rewrites it. Everything after the commit is lost. Commit and push the three paths **only after the
  log says `DONE`**. If a snapshot is needed mid-run, copy the files somewhere else and share the copy.

## 4. On the first PC afterwards

`git pull`, then count mini's Verina total over all of its runs: its verified rows, plus the 76 from before. That gives
the "L_spec, GPT-5.4 mini alone" Verina number for the comparison table, next to plain mini 147 (inflated by the helper
leak) and plain GPT-5.4 163 (158 fair).

## 5. Results (final, 2026-12-21) and how to read them

**GPT-5.4 mini, L_spec joint, on the 78 Verina tasks it had never run: 64/78 verified** (fresh-process check, 0
errors). Advanced: 23/33. Basic: 41/45. Prover: commit `c12287c`, unchanged for the whole run; the resume lines in the
log name later commits (`9cf959f`) that only add results and this handoff. 242 model calls. **Cost about USD 1.28**
of the USD 5 cap. The cost is in four parts because the cost counter restarts at each resume: $0.51 before the first
resume, about $0.08 in the lost attempts, $0.684 after the `resume Mon Dec 21 10:18` line, and $0.009 for basic_15
alone.

**Mini alone on all of Verina (L_spec joint): 76 + 64 = 140/177 verified.** The 76 are the tasks it verified on the
99 it ran earlier. The two sets do not overlap and together cover all 177. For comparison, §4: plain mini 147
(inflated by the helper leak), plain GPT-5.4 163 (158 fair).

**The 14 failures:**

| task | detail | what it means |
|---|---|---|
| advanced_13, 24, 4, 44, 46 | goal 1 failed 4 times | the model's first step was refused four times. advanced_24's steps were partly false (the prover found counterexamples); most of the rest were unproved |
| basic_38 | goal 9 failed 4 times | it got to goal 9, then four refusals (25 calls) |
| advanced_49, 53, 55, 57, 72 | out of time | hit the 30-minute limit. The limit is checked only between prover steps, so some ran 50–60 minutes |
| basic_2, 24, 34 | out of time | **these three passed on their first attempt** (below) and timed out in the rerun |

**What went wrong during the run, and what was done about it:**
1. **08:18: the run stopped** when the Claude Code session that started it ended. It had done 34 tasks. It was
   restarted at 08:52, detached (`nohup`), with `--max-usd 4.49`.
2. **09:00: rows lost.** A mid-run snapshot push (`git pull --rebase --autostash`) replaced the results file and the
   log on disk. The run kept writing to the old, nameless copies (see §3: do not push mid-run). The rows for
   **basic_15 to basic_37** were lost. The run was stopped at 10:02 and restarted at 10:18, re-running those tasks
   with fresh model calls.
3. **The rerun ran slower.** The Mac had restarted at about 08:48, and the first REPL start took about 30 minutes. One
   step type took about 1014 s several times (the shape tactics in `specials`, on basic_22 and basic_24), plus time
   the timings do not record (basic_2, basic_34).
4. **basic_15**'s rerun row timed out only because of the 30-minute REPL start, which counted against the task. Its
   2 calls never had the time. That row was removed (kept in
   `mini78_lost_first_attempt/removed_row_basic_15_setup_timeout.jsonl`), and basic_15 was run again alone: SOLVED in
   61 s.

**First attempt vs rerun** for the tasks whose first-attempt rows were lost (outcomes from the live log watch and the
certificate files; the first-attempt certificates are in
[`benchmarks/results/lspec/mini78_lost_first_attempt/`](benchmarks/results/lspec/mini78_lost_first_attempt/) and never
had the fresh-process check):

| task | first attempt | rerun (official) |
|---|---|---|
| basic_16, 17, 18, 19, 20, 22, 26, 28, 29, 3, 30, 31, 35, 36 | passed | passed |
| basic_15 | passed (39 s) | passed (run alone, see 4.) |
| basic_2, 24, 34 | passed (22 s, 256 s; basic_34 time not recorded) | **out of time** |
| basic_32 | failed (goal 1 failed 4 times) | **passed** (4 calls) |
| basic_37 | still running when stopped | passed |

**The official count is 64/78**: rows with `outcome: SOLVED`, every one fresh-process checked. If each task were counted
by its first attempt, it would be 66/78 (+3 for basic_2, 24 and 34, −1 for basic_32), but those first-attempt
certificates were never fresh-process checked. Report 64 and mention 66 only with that caveat.

**Reading `run_verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint.jsonl` (one row per task, 78 rows):**

| field | meaning |
|---|---|
| `outcome` | `SOLVED`: the fresh-process check compiled the certificate (this is what counts). `UNVERIFIED`: the REPL proved it but the fresh-process check did not (none here). `EXHAUSTED`: the model ran out of attempts or the task ran out of time (`detail` says which). `CERTIFIED` appears only mid-run, before the check. |
| `verified` | the fresh-process check's verdict (`false` for `EXHAUSTED`). |
| `file_check` | the check's details: `verified`, `exit_code`, `errors`, `axioms`, `tests_true`/`tests_expected`, `seconds`. |
| `calls`, `retractions`, `seconds` | model calls, retractions of earlier steps, wall time for the task. |
| `timing` | prover time by phase (`cascade`, `specials`, `hammer`, `certify`, ...). It does not cover every second of `seconds`. |
| `tree` / `steps` | the model's derivation and each step with its feedback, which can be replayed with `--model replay:<this file>`. |

- **Certificates:** `verified/verina_openai-gpt-5.4-mini_ex2cross_mini78_1221_joint/<task>.lean`, one per `SOLVED`
  row: 64 files. Three stale first-attempt files (basic_2, 24, 34) were moved out, so the folder matches the rows.
- **The log** (`log_mini78_1221.txt`) has each prompt, reply and refusal reason, the `resume ...` and `rerun ...`
  lines, and the final line `verina openai:gpt-5.4-mini joint: 64/78 tasks solved (verified certificate)`. Its lines
  for basic_15 to basic_37's first attempts are missing (see 2.).
- **Fairness:** no `--fitted` (no task-specific lemmas), `--examples 2 --pool cross`, one model (joint). These are the
  settings of mini's earlier Verina runs, so the counts can be added.

**Next (no model calls).** Most failures were unproved steps or timeouts, not counterexamples. As was done for GPT-5.4
(advanced_8, 12, 30), fix the prover, then replay the saved replies at no cost:
`--model replay:<this results file> --only <task>`. Report anything solved that way separately from the 64. Start
with the slow `specials` step (about 1014 s on basic_22 and basic_24): a shape tactic seems to run to a long limit
instead of failing fast.

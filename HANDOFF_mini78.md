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

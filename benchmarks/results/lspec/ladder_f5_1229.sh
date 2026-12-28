#!/bin/bash
# 2026-12-29: the escalation ladder on framework F5 (8e87229), the commit of gpt-4.1's last run (gpt41_f5fail_1229.sh), so
# every compared HumanEval number shares one framework. GPT-5.4 mini on every task (cap USD 3), then GPT-5.4 on mini's
# failures only (cap USD 6). Same settings as gpt-4.1: joint, 2 cross-pool examples, default retries, 1800 s per task.
set -e
cd "$(dirname "$0")/../../.."
FRAMEWORK=8e87229205041a3234ee3d8b0cf1cf30c2c83238
R=benchmarks/results/lspec; LOG=$R/log_ladder_f5_1229.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ] || [ -n "$(git diff --name-only $FRAMEWORK HEAD -- FormalLLM benchmarks/*.py)" ]; then
  echo "the framework differs from $FRAMEWORK: this ladder must run on gpt-4.1's framework"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) mini humaneval ALL cap 3.00, prover $(git rev-parse HEAD) (framework of $FRAMEWORK)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mf5_1229 --max-usd 3.00 --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
python - > $R/mini_f5_failed_1229.txt <<'PY'
import json
rows = {}
for line in open("benchmarks/results/lspec/run_humaneval_openai-gpt-5.4-mini_ex2cross_mf5_1229_joint.jsonl", encoding="utf8"):
    r = json.loads(line); rows[r["id"]] = rows.get(r["id"], False) or (r.get("outcome") == "SOLVED" and bool(r.get("verified")))
print(" ".join(t for t, ok in rows.items() if not ok))
PY
echo "mini done $(date): $(wc -w < $R/mini_f5_failed_1229.txt) failures; GPT-5.4 on them, cap 6.00" >> $LOG
if [ -s $R/mini_f5_failed_1229.txt ]; then
  python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
    --tag g54f5_1229 --max-usd 6.00 --paid-ok --task-timeout 1800 --only $(cat $R/mini_f5_failed_1229.txt) >> $LOG 2>&1 < /dev/null
fi
echo "DONE $(date)" >> $LOG

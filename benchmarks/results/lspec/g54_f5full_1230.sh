#!/bin/bash
# 2026-12-30, owner approved: GPT-5.4 itself on every HumanEval task it has not run on framework F5 (8e87229), so "GPT-5.4"
# can be reported without mini. The other 15 (mini's failures) ran once on F5 on 2026-12-29 (tag g54f5_1229, 9 solved): those
# rows plus this run are one GPT-5.4 pass over all 162. Same settings as every F5 run. Prof key, cap USD 16. Rerun to resume.
set -e
cd "$(dirname "$0")/../../.."
FRAMEWORK=8e87229205041a3234ee3d8b0cf1cf30c2c83238
R=benchmarks/results/lspec; LOG=$R/log_g54_f5full_1230.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ] || [ -n "$(git diff --name-only $FRAMEWORK HEAD -- FormalLLM benchmarks/*.py)" ]; then
  echo "the framework differs from $FRAMEWORK"; exit 1
fi
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
IDS=$(python - <<'PY'
import json
def ids(name):
    path = "benchmarks/results/lspec/run_humaneval_openai-" + name + "_joint.jsonl"
    return [json.loads(line)["id"] for line in open(path, encoding="utf8") if line.strip()]
done = set(ids("gpt-5.4_ex2cross_g54f5_1229"))
print(" ".join(t for t in ids("gpt-5.4-mini_ex2cross_mf5_1229") if t not in done))
PY
)
if [ "$(wc -w <<< "$IDS")" -ne 147 ]; then echo "expected 147 tasks, got $(wc -w <<< "$IDS")" | tee -a $LOG; exit 1; fi
echo "start $(date) gpt-5.4 on 147 tasks, cap 16.00, prover $(git rev-parse HEAD) (framework of $FRAMEWORK)" >> $LOG
OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 \
  --workflow joint --examples 2 --pool cross --tag g54f5rest_1230 --max-usd 16.00 --paid-ok --task-timeout 1800 --only $IDS \
  >> $LOG 2>&1 < /dev/null || echo "exit code $?" >> $LOG
echo "DONE $(date)" >> $LOG

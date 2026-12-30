#!/bin/bash
# 2026-12-30, owner approved: a second pass on framework F5 (8e87229), first-pass failures only, for both models alike.
# gpt-4.1 on its 17 HumanEval failures of gpt41f5full_1230 (cap USD 4), then GPT-5.4 mini on its 15 failures of mf5_1229
# (cap USD 1). Same settings as the first pass. Report the union as "two passes", never as a single run. Rerun to resume.
set -e
cd "$(dirname "$0")/../../.."
FRAMEWORK=8e87229205041a3234ee3d8b0cf1cf30c2c83238
R=benchmarks/results/lspec; LOG=$R/log_pass2_f5_1230.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ] || [ -n "$(git diff --name-only $FRAMEWORK HEAD -- FormalLLM benchmarks/*.py)" ]; then
  echo "the framework differs from $FRAMEWORK"; exit 1
fi
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
failures() {
  python - "$1" <<'PY'
import json, sys
rows = {}
for line in open(sys.argv[1], encoding="utf8"):
    if line.strip():
        r = json.loads(line); rows[r["id"]] = rows.get(r["id"], False) or (r.get("outcome") == "SOLVED" and bool(r.get("verified")))
print(" ".join(t for t, ok in rows.items() if not ok))
PY
}
second_pass() {  # model, first-pass results, tag, cap, expected number of failures
  local ids; ids=$(failures "$2")
  if [ "$(wc -w <<< "$ids")" -ne "$5" ]; then echo "expected $5 failures in $2, got: $ids" | tee -a $LOG; exit 1; fi
  echo "start $(date) $1 cap $4 on: $ids; prover $(git rev-parse HEAD) (framework of $FRAMEWORK)" >> $LOG
  OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) python benchmarks/lspec_run.py --dataset humaneval --model openai:$1 \
    --workflow joint --examples 2 --pool cross --tag $3 --max-usd $4 --paid-ok --task-timeout 1800 --only $ids \
    >> $LOG 2>&1 < /dev/null || echo "exit code $? from $1" >> $LOG
  echo "DONE $1 $(date)" >> $LOG
}
second_pass gpt-4.1-2025-04-14 $R/run_humaneval_openai-gpt-4.1-2025-04-14_ex2cross_gpt41f5full_1230_joint.jsonl gpt41f5p2_1230 4.00 17
second_pass gpt-5.4-mini $R/run_humaneval_openai-gpt-5.4-mini_ex2cross_mf5_1229_joint.jsonl mf5p2_1230 1.00 15
echo "ALL DONE $(date)" >> $LOG

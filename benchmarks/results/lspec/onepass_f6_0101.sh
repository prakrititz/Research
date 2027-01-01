#!/bin/bash
# 2027-01-01, owner approved: one fresh pass of gpt-4.1 and one of GPT-5.4 over all 162 HumanEval tasks on framework F6 (42acf9c),
# same settings as the F5 passes. Prof key, cap USD 9 per model. Started only after the F6 gold regression passes. Both scores are
# reported whatever they are. Rerun to resume; tasks cut off by the network are run again within the same cap.
set -e
cd "$(dirname "$0")/../../.."
FRAMEWORK=42acf9c; CAP=9.00; R=benchmarks/results/lspec
same() { [ -z "$(git status --porcelain FormalLLM benchmarks/*.py)" ] && [ -z "$(git diff --name-only $FRAMEWORK HEAD -- FormalLLM benchmarks/*.py)" ]; }
same || { echo "the framework differs from $FRAMEWORK"; exit 1; }
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
rm -f $R/awake_f6.stop
python -c "
import ctypes, os, sys, time
ctypes.windll.kernel32.SetThreadExecutionState(0x80000001)
while not os.path.exists(sys.argv[1]): time.sleep(10)
" $R/awake_f6.stop &
trap 'touch $R/awake_f6.stop; wait; rm -f $R/awake_f6.stop' EXIT
for SPEC in gpt-4.1-2025-04-14:gpt41f6_0101 gpt-5.4:g54f6_0101; do
  MODEL=${SPEC%%:*}; TAG=${SPEC##*:}; LOG=$R/log_${TAG}.txt; OUT=$R/run_humaneval_openai-${MODEL}_ex2cross_${TAG}_joint.jsonl
  for ROUND in $(seq 12); do
    LEFT=$(python - "$OUT" "$LOG" "$CAP" <<'PY'
import json, os, re, sys
out, log, cap = sys.argv[1:]
if os.path.exists(out):
    lines = [l for l in open(out, encoding="utf8") if l.strip()]
    cut = [l for l in lines if json.loads(l)["outcome"] == "NETWORK"]
    if cut:
        open(out.replace(".jsonl", "_network_cut.jsonl.txt"), "a", encoding="utf8").writelines(cut)
        open(out, "w", encoding="utf8").writelines(l for l in lines if l not in cut)
spent, last = 0.0, 0.0
for line in open(log, encoding="utf8", errors="replace") if os.path.exists(log) else []:
    if line.startswith("start "):
        spent, last = spent + last, 0.0
    found = re.search(r"Cumulative Total: \$([0-9.]+)", line)
    if found:
        last = float(found.group(1))
print(f"{float(cap) - spent - last:.2f}")
PY
)
    case $LEFT in -*|0.0*) echo "cap reached: USD $LEFT left" >> $LOG; break;; esac
    until curl -s -o /dev/null -m 15 https://api.openai.com/v1/models; do sleep 60; done
    same || { echo "the framework changed during the run" >> $LOG; exit 1; }
    echo "start $(date) round $ROUND $MODEL, all HumanEval minus the finished ones, USD $LEFT of $CAP left, prover $(git rev-parse HEAD) (framework of $FRAMEWORK)" >> $LOG
    OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL \
      --workflow joint --examples 2 --pool cross --tag $TAG --max-usd $LEFT --paid-ok --task-timeout 1800 \
      >> $LOG 2>&1 < /dev/null || { echo "exit code $?" >> $LOG; break; }
    grep -q '"outcome": "NETWORK"' $OUT || break
    echo "network lost $(date): waiting to resume" >> $LOG
  done
  echo "DONE $(date)" >> $LOG
done

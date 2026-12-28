#!/bin/bash
# 2026-12-28, owner: "we need gpt 4.1 results more than 150 ... if you modify run in gpt 5.4 too ... same framework".
# Full run of framework F3 (frozen at launch; see the commit logged below): gpt-4.1-2025-04-14 on every HumanEval
# task, default retries (attempts 4 / retractions 3), joint workflow, 2 cross-pool examples, 1800 s per task.
# Prof key, cap USD 12. The mini -> GPT-5.4 ladder is re-run on the same commit afterwards.
set -e
cd "$(dirname "$0")/../../.."
MODEL=gpt-4.1-2025-04-14; CAP=12.00; TAG=gpt41f3_1228
R=benchmarks/results/lspec; LOG=$R/log_gpt41_f3full_1228.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL humaneval ALL cap $CAP default retries, prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

#!/bin/bash
# 2026-12-26, owner's go: gpt-4.1-2025-04-14 again on its 48 HumanEval failures of gpt41_1226 (attempts 2 / retractions 1),
# now with the default retry budget (attempts 4 / retractions 3), the same as every other benchmarked L_spec run.
# Cap USD 5.10 (total with gpt41_1226 <= USD 10), prof key. Prover = HEAD of main at launch.
set -e
cd "$(dirname "$0")/../../.."
MODEL=gpt-4.1-2025-04-14; CAP=5.10; TAG=gpt41f48_1226
R=benchmarks/results/lspec; LOG=$R/log_gpt41f48_humaneval_1226.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL dataset humaneval cap $CAP default retries, 48 failures, prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 --only $(cat $R/gpt41_failed48_1226.txt) >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

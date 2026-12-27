#!/bin/bash
# 2026-12-27, owner: "we need gpt 4.1 results more than 150 ... keep finding out yourself for another 2 days".
# Probe of framework F2 (commit at launch; nested comprehensions, hints, step strategy + optional plan, value at a
# counter-example): gpt-4.1-2025-04-14 on its HumanEval failures after gpt41_1226 + gpt41f48_1226 + gpt41u18_1227,
# default retries (attempts 4 / retractions 3), same settings otherwise. Prof key, cap USD 6.
# A probe only: the comparison numbers come from full runs of every model on one frozen framework.
set -e
cd "$(dirname "$0")/../../.."
MODEL=gpt-4.1-2025-04-14; CAP=6.00; TAG=gpt41f2probe_1227
R=benchmarks/results/lspec; LOG=$R/log_gpt41_f2probe_1227.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL humaneval cap $CAP default retries, failures $(wc -w < $R/gpt41_failed_1227.txt), prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 --only $(cat $R/gpt41_failed_1227.txt) >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

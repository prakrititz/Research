#!/bin/bash
# 2026-12-26, owner's go: GPT-4-class stand-in for Refine4LLM's GPT-4 (the original gpt-4 / gpt-4-turbo are no longer
# served; checked GET /v1/models 2026-12-26). Model pinned: gpt-4.1-2025-04-14. HumanEval only (the paper reports only
# HumanEval). Same framework as every benchmarked L_spec run (joint, --examples 2 --pool cross, no --fitted, 30 min per
# task) except fewer retries on failing goals (--attempts 2 --retractions 1, defaults 4 / 3) to keep it cheap.
# Hard cap USD 10, prof key (../.api_nus). The prover is HEAD of main at launch, written into the log.
set -e
cd "$(dirname "$0")/../../.."
MODEL=gpt-4.1-2025-04-14; CAP=10; TAG=gpt41_1226
R=benchmarks/results/lspec; LOG=$R/log_gpt41_humaneval_1226.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL dataset humaneval cap $CAP attempts 2 retractions 1 prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --attempts 2 --retractions 1 --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

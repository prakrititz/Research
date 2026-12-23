#!/bin/bash
# PREPARED 2026-12-24, NOT LAUNCHED: needs the owner's go (paid; larger than the efficiency runs).
# GPT-4-class model through the exact current L_spec framework, for the like-for-like comparison with Refine4LLM
# (instruction-tuned GPT-4, 150/164 HumanEval). The original gpt-4 / gpt-4-turbo are no longer served on our keys
# (GET /v1/models, 2026-12-24); the closest is gpt-4o (2024). gpt-4.1 also works: MODEL=gpt-4.1.
# Same settings as every benchmarked L_spec run: joint, --examples 2 --pool cross, no --fitted, 30 min per task.
# Prof key (../.api_nus). The prover is HEAD of main at launch, written into the log.
#
# Usage:  DATASET=humaneval CAP=35 bash benchmarks/results/lspec/gpt4_run_PREP.sh      (then DATASET=verina)
# Estimate (avg 4.4k prompt + 0.5k completion tokens per call, from 2460 logged calls; gpt-4o $2.50/$10 per M):
#   ~$0.016 per call; ~6 calls per task if it solves like mini, more for failures -> roughly $15-30 per dataset.
#   gpt-4.1 ($2/$8) is ~20% cheaper. Cap: $35 per dataset.
set -e
MODEL=${MODEL:-gpt-4o}; DATASET=${DATASET:-humaneval}; CAP=${CAP:-35}
R=benchmarks/results/lspec; TAG=${MODEL//./}_$(date +%m%d); LOG=$R/log_${MODEL//./}_${DATASET}_$(date +%m%d).txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL dataset $DATASET cap $CAP prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset $DATASET --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

#!/bin/bash
# 2026-12-30, owner: gpt-4.1 on the same framework as the latest mini / GPT-5.4 runs. One fresh full run of
# gpt-4.1-2025-04-14 on every HumanEval task on framework F5 (8e87229), same settings as ladder_f5_1229.sh: joint,
# 2 cross-pool examples, default retries, 1800 s per task. Prof key, cap USD 8. Tasks solved in earlier runs are
# included on purpose, so the score is one run on one framework. Then the strict gold Verina regression that this run
# interrupted (chain_f5_1229.sh) resumes: same tag, finished tasks are kept. Rerun this script to resume either part.
set -e
cd "$(dirname "$0")/../../.."
FRAMEWORK=8e87229205041a3234ee3d8b0cf1cf30c2c83238
MODEL=gpt-4.1-2025-04-14; CAP=8.00; TAG=gpt41f5full_1230
R=benchmarks/results/lspec; LOG=$R/log_gpt41_f5full_1230.txt; V=$R/log_gold_reg_verina_1229.txt
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ] || [ -n "$(git diff --name-only $FRAMEWORK HEAD -- FormalLLM benchmarks/*.py)" ]; then
  echo "the framework differs from $FRAMEWORK"; exit 1
fi
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL humaneval ALL cap $CAP default retries, prover $(git rev-parse HEAD) (framework of $FRAMEWORK)" >> $LOG
OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL \
  --workflow joint --examples 2 --pool cross --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG
echo "resume $(date) prover $(git rev-parse --short HEAD)" >> $V
python benchmarks/lspec_run.py --dataset verina --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag reg1229 >> $V 2>&1 < /dev/null
echo "DONE verina $(date)" >> $V

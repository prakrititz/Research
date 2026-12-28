#!/bin/bash
# 2026-12-28. Framework F4 (F3 + named translator slips, Refine.find_reverse_range'_cases, search tactics; frozen at
# launch, see the commit logged below): gpt-4.1-2025-04-14 on the 12 HumanEval tasks no gpt-4.1 run has solved
# (F1 1226, f48, u18, F2 probe, F3 full: union 150/162). Only failures are re-run (owner's rule). Default retries,
# joint, 2 cross-pool examples, 1800 s per task. Prof key, cap USD 4.
set -e
cd "$(dirname "$0")/../../.."
MODEL=gpt-4.1-2025-04-14; CAP=4.00; TAG=gpt41f4_1228
R=benchmarks/results/lspec; LOG=$R/log_gpt41_f4fail_1228.txt
TASKS="he_001_separate_paren_groups he_009_rolling_max he_020_find_closest_elements he_038_decode_cyclic
he_071_triangle_area he_083_starts_one_ends he_087_get_row he_099_closest_integer he_111_histogram
he_118_get_closest_vowel he_132_is_nested he_135_can_arrange"
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) model $MODEL humaneval 12 never-solved cap $CAP default retries, prover $(git rev-parse HEAD)" >> $LOG
python benchmarks/lspec_run.py --dataset humaneval --model openai:$MODEL --workflow joint --examples 2 --pool cross \
  --only $TASKS --tag $TAG --max-usd $CAP --paid-ok --task-timeout 1800 >> $LOG 2>&1 < /dev/null
echo "DONE $(date)" >> $LOG

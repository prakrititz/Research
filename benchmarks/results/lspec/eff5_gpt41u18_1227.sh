#!/bin/bash
# 2026-12-27, owner's go ("yes"): two small paid runs, one after the other (one Lean job at a time), prof key.
# 1. GPT-5.4 mini, L_spec joint, on the 5 tasks whose verified mini programs are still brute force (speed re-test with
#    10^9+7): he_077, he_060, verina_basic_43, verina_basic_53, verina_advanced_23. Same settings as eff15_1225. Cap USD 0.50.
# 2. gpt-4.1-2025-04-14 on its 18 HumanEval failures that gpt41f48_1226 did not reach before its cap, default retries
#    (same as gpt41f48_1226). Cap USD 3.00 (gpt-4.1 total <= USD 13.01).
set -e
cd "$(dirname "$0")/../../.."
R=benchmarks/results/lspec
if [ -n "$(git status --porcelain FormalLLM benchmarks/*.py)" ]; then
  echo "uncommitted prover/framework changes: commit first so the run names its exact prover"; exit 1
fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
L=$R/log_eff5_mini_1227.txt
echo "start $(date) prover $(git rev-parse HEAD)" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff5_1227 --max-usd 0.30 --paid-ok --task-timeout 1800 --only he_060_sum_to_n he_077_iscube >> $L 2>&1 < /dev/null || true
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff5_1227 --max-usd 0.20 --paid-ok --task-timeout 1800 --only verina_basic_43 verina_basic_53 \
  verina_advanced_23 >> $L 2>&1 < /dev/null || true
echo "DONE $(date)" >> $L
L=$R/log_gpt41u18_humaneval_1227.txt
echo "start $(date) model gpt-4.1-2025-04-14 humaneval cap 3.00 default retries, 18 unreached, prover $(git rev-parse HEAD)" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-4.1-2025-04-14 --workflow joint --examples 2 --pool cross \
  --tag gpt41u18_1227 --max-usd 3.00 --paid-ok --task-timeout 1800 --only $(cat $R/gpt41_unreached18_1227.txt) >> $L 2>&1 < /dev/null
echo "DONE $(date)" >> $L

#!/bin/bash
# PAID, owner approved 2026-12-23: GPT-5.4 mini, L_spec joint, on its 38 Verina failures (minireplay_1221/still_failing.txt)
# on today's prover. Prof key (../.api_nus; the own key returns 401), hard cap USD 1.50, 30 minutes per task, same settings
# as mini's earlier Verina runs (no --fitted, --examples 2 --pool cross).
R=benchmarks/results/lspec; D=$R/minireplay_1221
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) prover $(git rev-parse --short HEAD)" >> $R/log_mini38_1223.txt
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mini38_1223 --max-usd 1.50 --paid-ok --task-timeout 1800 --only $(cat $D/still_failing.txt) \
  >> $R/log_mini38_1223.txt 2>&1 < /dev/null
echo "DONE $(date)" >> $R/log_mini38_1223.txt

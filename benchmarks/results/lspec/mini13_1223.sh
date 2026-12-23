#!/bin/bash
# PAID, owner approved 2026-12-23: GPT-5.4 mini, L_spec joint, on the 13 Verina failures mini38_1223 did not reach (cap)
# on today's prover. Prof key (../.api_nus; the own key returns 401), hard cap USD 3.00, 30 minutes per task, same settings
# as mini's earlier Verina runs (no --fitted, --examples 2 --pool cross).
R=benchmarks/results/lspec; D=$R/minireplay_1221
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) prover $(git rev-parse --short HEAD)" >> $R/log_mini13_1223.txt
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mini13_1223 --max-usd 3.00 --paid-ok --task-timeout 1800 --only verina_advanced_80 verina_basic_102 verina_basic_104 verina_basic_2 verina_basic_24 verina_basic_27 verina_basic_33 verina_basic_34 verina_basic_38 verina_basic_51 verina_basic_69 verina_basic_89 verina_basic_90 \
  >> $R/log_mini13_1223.txt 2>&1 < /dev/null
echo "DONE $(date)" >> $R/log_mini13_1223.txt

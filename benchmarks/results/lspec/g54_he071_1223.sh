#!/bin/bash
# GPT-5.4, L_spec joint, on he_071 alone after the third round of fixes (0721f33: isqrt library fact; the rounded-square-root
# tactics accept either product order and the value up to casts). Prof key, hard cap USD 1.00
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he071_1223 --max-usd 1.00 --paid-ok --task-timeout 2400 --only he_071_triangle_area \
  >> benchmarks/results/lspec/log_g54_he071_1223.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he071_1223.txt

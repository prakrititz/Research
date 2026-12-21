#!/bin/bash
# GPT-5.4, L_spec joint, second attempt at the 3 HumanEval tasks whose he8_1221 designs failed (he_001, he_025, he_071);
# owner 2026-12-21 "you need to reach 159". Prof key, hard cap USD 1.87 (the rest of the USD 6 approved for the 8 tasks)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he3_1221 --max-usd 1.87 --paid-ok --task-timeout 2400 --only he_071_triangle_area he_025_factorize \
  he_001_separate_paren_groups >> benchmarks/results/lspec/log_g54_he3_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he3_1221.txt

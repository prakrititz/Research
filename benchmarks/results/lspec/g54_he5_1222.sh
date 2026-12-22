#!/bin/bash
# GPT-5.4 (owner 12-22: "not mini only 5.4"), L_spec joint, on the three tasks issue #10 made provable (he_015, he_019,
# he_086) and the two still unsolved (he_025, he_071). Prof key, hard cap USD 2.50
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he5_1222 --max-usd 2.50 --paid-ok --task-timeout 2400 \
  --only he_015_string_sequence he_019_sort_numbers he_086_anti_shuffle he_025_factorize he_071_triangle_area \
  >> benchmarks/results/lspec/log_g54_he5_1222.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he5_1222.txt

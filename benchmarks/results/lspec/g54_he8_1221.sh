#!/bin/bash
# GPT-5.4, L_spec joint, on the 8 HumanEval tasks only the reference derivations prove (owner 2026-12-21: "I need 159 as
# model result"); escalation ladder, prof key, hard cap USD 6, no fitted helpers
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he8_1221 --max-usd 6 --paid-ok --task-timeout 2400 --only he_001_separate_paren_groups he_025_factorize \
  he_059_largest_prime_factor he_071_triangle_area he_099_closest_integer he_111_histogram he_114_min_sub_array_sum \
  he_129_min_path >> benchmarks/results/lspec/log_g54_he8_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he8_1221.txt

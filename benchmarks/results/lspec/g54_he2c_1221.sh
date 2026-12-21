#!/bin/bash
# GPT-5.4, L_spec joint, on he_025 and he_071 after the second round of root-cause fixes (enumeration ladder refused;
# trial-division tactic for both result forms and bound orders). Prof key, hard cap USD 1.05 (the rest of the USD 2.00)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he2c_1221 --max-usd 1.05 --paid-ok --task-timeout 2400 --only he_025_factorize he_071_triangle_area \
  >> benchmarks/results/lspec/log_g54_he2c_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he2c_1221.txt

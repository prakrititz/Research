#!/bin/bash
# GPT-5.4, L_spec joint, on he_025 and he_071 after both rounds of 12-22/23 fixes (a9a8425, cb9260a: wide falsifier, primeFactorsList, ((e) as rat), parenthesised
# bounded forall; sqrt hint, Rat.sqrt refused, either product order). Prof key, hard cap USD 2.00
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he2f_1223 --max-usd 2.00 --paid-ok --task-timeout 2400 --only he_025_factorize he_071_triangle_area \
  >> benchmarks/results/lspec/log_g54_he2f_1223.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he2f_1223.txt

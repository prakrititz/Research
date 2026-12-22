#!/bin/bash
# GPT-5.4, L_spec joint, on he_025 and he_071 after the 12-22 root-cause fixes (a9a8425: falsifier reads the parenthesised
# bounded forall; sqrt hint, Rat.sqrt refused, either product order). Prof key, hard cap USD 1.70 (the rest of USD 2.00; the he2d run died with the session at USD 0.30, no result)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he2e_1222 --max-usd 1.70 --paid-ok --task-timeout 2400 --only he_025_factorize he_071_triangle_area \
  >> benchmarks/results/lspec/log_g54_he2e_1222.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he2e_1222.txt

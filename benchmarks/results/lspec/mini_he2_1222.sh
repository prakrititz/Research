#!/bin/bash
# GPT-5.4 mini (escalation ladder, first rung), L_spec joint, on he_025 and he_071 after the root-cause fixes
# (trial-division tactic, vacuous-bind refusal, enumeration ladder). Own key, hard cap USD 0.50
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mhe2_1222 --max-usd 0.50 --paid-ok --task-timeout 2400 --only he_025_factorize he_071_triangle_area \
  >> benchmarks/results/lspec/log_mini_he2_1222.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_mini_he2_1222.txt

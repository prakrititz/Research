#!/bin/bash
# GPT-5.4 mini, L_spec joint, on the 78 Verina tasks it never ran (owner approved 2026-12-21, hard cap USD 5, own key)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api) FORMALLLM_LEAN_STANDBY=0
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mini78_1221 --max-usd 5 --paid-ok --task-timeout 1800 --only $(cat benchmarks/results/lspec/mini78_1221_tasks.txt) \
  >> benchmarks/results/lspec/log_mini78_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_mini78_1221.txt

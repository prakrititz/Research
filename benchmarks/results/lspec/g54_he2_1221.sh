#!/bin/bash
# GPT-5.4, L_spec joint, on he_071 and he_025 after the prover fixes for their designs (7a36d9d, bae92e5): fix-then-infer.
# Prof key, hard cap USD 0.80 (the last of the USD 6 approved for these HumanEval tasks)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he2_1221 --max-usd 0.80 --paid-ok --task-timeout 2400 --only he_071_triangle_area he_025_factorize \
  >> benchmarks/results/lspec/log_g54_he2_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he2_1221.txt

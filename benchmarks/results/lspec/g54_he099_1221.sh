#!/bin/bash
# GPT-5.4, L_spec joint, on he_099 alone after its prover gap was fixed (402a872): fix-then-infer; the saved he8_1221 replies
# never reached the fractional-part >= 1/2 branch. Prof key, hard cap USD 1 (inside the USD 6 approved for the 8 tasks)
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross \
  --tag he099_1221 --max-usd 1 --paid-ok --task-timeout 2400 --only he_099_closest_integer \
  >> benchmarks/results/lspec/log_g54_he099_1221.txt 2>&1
echo DONE >> benchmarks/results/lspec/log_g54_he099_1221.txt

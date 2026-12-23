#!/bin/bash
# PAID, owner's standing go-ahead 2026-12-24 (work alone two days): the efficiency re-run. GPT-5.4 mini, L_spec joint,
# on the 11 Verina tasks whose verified programs were brute force (2^n), on the prover with the library's efficient
# algorithms (Refine.lisLength / lcs / maxProduct, the "every subsequence" hint, and the refusal of a program that lists
# every subsequence). Same settings as mini's Verina runs (no --fitted, --examples 2 --pool cross); prof key; cap USD 1.00.
R=benchmarks/results/lspec
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) prover $(git rev-parse --short HEAD) (+ uncommitted: $(git status --short FormalLLM | wc -l) files)" >> $R/log_eff11_mini_1224.txt
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff11_1224 --max-usd 1.00 --paid-ok --task-timeout 1800 --only verina_advanced_2 verina_advanced_3 \
  verina_advanced_4 verina_advanced_24 verina_advanced_25 verina_advanced_27 verina_advanced_31 verina_advanced_32 \
  verina_advanced_33 verina_advanced_34 verina_advanced_43 >> $R/log_eff11_mini_1224.txt 2>&1 < /dev/null
echo "DONE $(date)" >> $R/log_eff11_mini_1224.txt

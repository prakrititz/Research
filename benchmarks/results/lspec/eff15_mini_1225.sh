#!/bin/bash
# PAID, owner's standing go-ahead 2026-12-24 (work alone two days; "we don't want to do brute force", 12-24): the
# no-brute-force re-run. GPT-5.4 mini, L_spec joint, on the 15 tasks whose verified programs searched up to the input
# value or listed 10^n numbers / every walk (speed sweep 12-24), on the prover with the new efficient functions, their
# tactics and the SEARCH_FACTS hints. Same settings as mini's runs (no --fitted, --examples 2 --pool cross); prof key;
# cap USD 1.50 in all.
R=benchmarks/results/lspec
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
L=$R/log_eff15_mini_1225.txt
echo "start $(date) prover $(git rev-parse --short HEAD) (+ uncommitted: $(git status --short FormalLLM | wc -l) files)" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff15_1225 --max-usd 1.10 --paid-ok --task-timeout 1800 --only he_083_starts_one_ends he_129_min_path \
  he_024_largest_divisor he_031_is_prime he_049_modp he_059_largest_prime_factor he_060_sum_to_n \
  he_075_is_multiply_prime he_076_is_simple_power he_077_iscube he_150_x_or_y >> $L 2>&1 < /dev/null
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff15_1225 --max-usd 0.40 --paid-ok --task-timeout 1800 --only verina_basic_28 verina_basic_53 \
  verina_advanced_14 verina_advanced_23 >> $L 2>&1 < /dev/null
echo "DONE $(date)" >> $L

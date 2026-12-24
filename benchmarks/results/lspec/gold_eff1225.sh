#!/bin/bash
# 2026-12-25: strict gold (no model, no --fitted) on the tasks whose derivations were made efficient (no brute force)
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
R=benchmarks/results/lspec
L=$R/log_gold_eff1225b.txt
echo "start $(date) prover $(git rev-parse --short HEAD) + working tree" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag eff1225b \
  --only he_031_is_prime he_150_x_or_y he_024_largest_divisor he_059_largest_prime_factor he_075_is_multiply_prime \
  he_049_modp he_060_sum_to_n he_077_iscube he_083_starts_one_ends >> $L 2>&1 < /dev/null
python benchmarks/lspec_run.py --dataset verina --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag eff1225b \
  --only verina_basic_28 verina_basic_53 verina_basic_7 verina_basic_43 verina_advanced_14 verina_advanced_23 >> $L 2>&1 < /dev/null
echo "DONE $(date)" >> $L

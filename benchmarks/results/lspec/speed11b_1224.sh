#!/bin/bash
# Speed test (free, no model): plain-call programs that passed every test on the 11 brute-force Verina tasks, built
# exactly as the baseline scored them (task file, reference code_aux unless the reply wrote helpers, compat prelude).
export PYTHONIOENCODING=utf-8
L=benchmarks/results/lspec/log_speed11b_1224.txt
python benchmarks/lspec_speed.py --dataset verina --tag eff11_plain2 --only verina_advanced_2 verina_advanced_3 verina_advanced_4 verina_advanced_24 verina_advanced_25 verina_advanced_27 verina_advanced_31 verina_advanced_32 verina_advanced_33 verina_advanced_34 verina_advanced_43 \
  --baseline benchmarks/results/verina/baseline_gpt-5.4_noaux.jsonl benchmarks/results/verina/baseline_gpt-5.4.jsonl benchmarks/results/verina/baseline_gpt-5.4_lspec34.jsonl benchmarks/results/verina/baseline_gpt-5.4-mini.jsonl benchmarks/results/verina/baseline_gpt-5.4-mini_lspec34.jsonl >> $L 2>&1 < /dev/null
echo DONE >> $L

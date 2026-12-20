#!/bin/bash
# Re-check GPT-5.4 mini's saved replies on mini's failed tasks with the current prover (no model calls, 2026-12-20)
R=benchmarks/results/lspec; L=$R/log_mini_replay_1220.txt; export FORMALLLM_LEAN_STANDBY=0
run() { ds=$1; src=$2; shift 2; fit=""; case $src in *fitted*) fit="--fitted";; esac
  python benchmarks/lspec_run.py --dataset $ds --model replay-run:$R/$src $fit --tag mr1220 --task-timeout 1800 --only "$@" >> $L 2>&1; }
run humaneval run_humaneval_openai-gpt-5.4-mini_ex2cross_joint.jsonl he_001_separate_paren_groups he_009_rolling_max he_020_find_closest_elements he_025_factorize he_059_largest_prime_factor he_071_triangle_area he_087_get_row he_099_closest_integer he_111_histogram he_114_min_sub_array_sum he_129_min_path
run verina run_verina_openai-gpt-5.4-mini_ex2cross_joint.jsonl verina_advanced_1
run verina run_verina_openai-gpt-5.4-mini_ex2cross_v2_joint.jsonl verina_advanced_11 verina_advanced_23 verina_advanced_29
run verina run_verina_openai-gpt-5.4-mini_ex2cross_v2new1130_joint.jsonl verina_advanced_67 verina_basic_51 verina_basic_54 verina_basic_69 verina_basic_89 verina_basic_90
run verina run_verina_openai-gpt-5.4-mini_ex2cross_fitted_v2fit1129_joint.jsonl verina_advanced_42 verina_advanced_51 verina_advanced_10 verina_advanced_12 verina_advanced_30 verina_advanced_5 verina_advanced_52 verina_advanced_58 verina_advanced_62 verina_advanced_71 verina_advanced_75 verina_advanced_78 verina_advanced_79 verina_advanced_8 verina_advanced_80 verina_basic_102 verina_basic_104 verina_basic_27
echo DONE >> $L

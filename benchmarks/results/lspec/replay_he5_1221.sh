#!/bin/bash
# Re-check saved replies (no model calls, 2026-12-21) on the 5 HumanEval tasks whose prover gaps were fixed in 402a872/75191ea:
# GPT-5.4's he8_1221 replies first, then GPT-5.4 mini's original replies
R=benchmarks/results/lspec; L=$R/log_replay_he5_1221.txt; export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
T="he_059_largest_prime_factor he_099_closest_integer he_111_histogram he_114_min_sub_array_sum he_129_min_path"
python benchmarks/lspec_run.py --dataset humaneval --model replay-run:$R/run_humaneval_openai-gpt-5.4_ex2cross_he8_1221_joint.jsonl \
  --tag rg54_1221 --task-timeout 2400 --only $T >> $L 2>&1
echo DONE-g54 >> $L
python benchmarks/lspec_run.py --dataset humaneval --model replay-run:$R/run_humaneval_openai-gpt-5.4-mini_ex2cross_joint.jsonl \
  --tag rmini_1221 --task-timeout 2400 --only $T >> $L 2>&1
echo DONE >> $L

#!/bin/bash
# Strict gold (no --fitted) on the 3 HumanEval tasks whose specifications use the legacy String.splitOn " " (issue #10),
# after Refine.splitOn_space and the round-trip lemmas + the splitOn shape tactics
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
L=benchmarks/results/lspec/log_gold_split_1222.txt
python benchmarks/lspec_run.py --dataset humaneval --only he_015_string_sequence he_019_sort_numbers he_086_anti_shuffle \
  --model gold --attempts 1 --retractions 0 --tag split1222 >> $L 2>&1
echo DONE >> $L

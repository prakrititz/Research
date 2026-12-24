#!/bin/bash
# strict gold on the tasks the 12-24 shape tactics (filter-prefix exit, allsame_exit) can fire on
cd "$(dirname "$0")/../../.."
export PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset verina --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag shape1224 \
  --only verina_basic_34 verina_basic_38 verina_basic_41 verina_basic_60 > benchmarks/results/lspec/log_shape1224_verina.txt 2>&1
echo "DONE verina" >> benchmarks/results/lspec/log_shape1224_verina.txt
python benchmarks/lspec_run.py --dataset humaneval --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag shape1224 \
  --only he_007_filter_by_substring he_026_remove_duplicates he_029_filter_by_prefix he_030_get_positive he_051_remove_vowels \
  he_064_vowels_count he_066_digit_sum he_078_hex_key he_108_count_nums he_122_add_elements he_146_special_filter he_155_even_odd_count \
  > benchmarks/results/lspec/log_shape1224_humaneval.txt 2>&1
echo "DONE humaneval" >> benchmarks/results/lspec/log_shape1224_humaneval.txt

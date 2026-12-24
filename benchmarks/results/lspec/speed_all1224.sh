#!/bin/sh
# 2026-12-24: is any verified program (model or our own derivations) brute force? No model calls.
# 1. model programs, numbers = 10^9 (a loop over every value up to the input is slow), lists of 60
# 2. our derivations (strict gold certificates of 12-24), lists of 60 and numbers of 60
# 3. our derivations, numbers = 10^9
cd "$(dirname "$0")/../../.."
export PYTHONIOENCODING=utf-8
L=benchmarks/results/lspec
for d in humaneval verina; do
  python -u benchmarks/lspec_speed.py --dataset $d --first-fast --number 1000000000 --only $(cat $L/speed_numtasks_$d.txt) \
    --tag num_all1224 > $L/log_speed_${d}_num_all1224.txt 2>&1
done
for d in humaneval verina classic; do
  runs=$(ls $L/run_${d}_gold_*1224*_joint.jsonl | xargs -n1 basename)
  python -u benchmarks/lspec_speed.py --dataset $d --first-fast --runs $runs --tag gold1224 > $L/log_speed_${d}_gold1224.txt 2>&1
done
for d in humaneval verina; do
  runs=$(ls $L/run_${d}_gold_*1224*_joint.jsonl | xargs -n1 basename)
  python -u benchmarks/lspec_speed.py --dataset $d --first-fast --number 1000000000 --runs $runs --only $(cat $L/speed_numtasks_$d.txt) \
    --tag goldnum1224 > $L/log_speed_${d}_goldnum1224.txt 2>&1
done
echo ALL DONE

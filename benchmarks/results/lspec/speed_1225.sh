#!/bin/sh
# 2026-12-25: speed of the no-brute-force programs. No model calls.
# 1. final strict gold (reg1225, basic_43 from eff1225e), numbers = 10^9, on the tasks with number inputs
# 2. the mini runs of 12-25 and their replays, numbers = 10^9 and lists of 60
cd "$(dirname "$0")/../../.."
export PYTHONIOENCODING=utf-8
L=benchmarks/results/lspec
for d in humaneval verina; do
  runs="run_${d}_gold_reg1225_joint.jsonl"
  [ $d = verina ] && runs="$runs run_verina_gold_eff1225e_joint.jsonl"
  python -u benchmarks/lspec_speed.py --dataset $d --first-fast --number 1000000000 --runs $runs --only $(cat $L/speed_numtasks_$d.txt) \
    --tag goldnum1225 > $L/log_speed_${d}_goldnum1225.txt 2>&1
done
python -u benchmarks/lspec_speed.py --dataset humaneval --runs run_humaneval_gold_reg1225_joint.jsonl \
  --only he_083_starts_one_ends he_129_min_path --tag gold1225 > $L/log_speed_humaneval_gold1225.txt 2>&1
for d in humaneval verina; do
  runs=$(cd $L && ls run_${d}_*eff15_1225*_joint.jsonl run_${d}_*eff9_1225*_joint.jsonl run_${d}_*eff4_1225*_joint.jsonl 2>/dev/null)
  [ -n "$runs" ] || continue
  python -u benchmarks/lspec_speed.py --dataset $d --number 1000000000 --runs $runs --tag minieffnum1225 > $L/log_speed_${d}_minieffnum1225.txt 2>&1
  python -u benchmarks/lspec_speed.py --dataset $d --runs $runs --tag minieff1225 > $L/log_speed_${d}_minieff1225.txt 2>&1
done
echo DONE

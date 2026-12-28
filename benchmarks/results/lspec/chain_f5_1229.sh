#!/bin/bash
# 2026-12-29, on framework F5 (8e87229), one Lean job at a time: strict gold regression on HumanEval, then the
# mini -> GPT-5.4 ladder (ladder_f5_1229.sh), then strict gold regression on classic and Verina.
cd "$(dirname "$0")/../../.."
R=benchmarks/results/lspec
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
gold() {
  L=$R/log_gold_reg_${1}_1229.txt
  echo "start $(date) prover $(git rev-parse --short HEAD)" >> $L
  python benchmarks/lspec_run.py --dataset $1 --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag reg1229 >> $L 2>&1 < /dev/null
  echo "DONE $1 $(date)" >> $L
}
gold humaneval
bash $R/ladder_f5_1229.sh
gold classic
gold verina
echo "CHAIN DONE $(date)" >> $R/log_chain_f5_1229.txt

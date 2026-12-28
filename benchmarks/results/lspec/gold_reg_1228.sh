#!/bin/bash
# Strict gold regression (free, no model, no --fitted) on all of Verina, HumanEval and classic, on framework F4 (F3 + named slips, reverse-find lemma, search tactics), after the no-brute-force
# change (efficient derivations, new lemmas and tactics; lemmas.py changed, so the verdict cache is cold). 30 min per task.
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
R=benchmarks/results/lspec
for D in humaneval classic verina; do
  L=$R/log_gold_reg_${D}_1228.txt
  echo "start $(date) prover $(git rev-parse --short HEAD)" >> $L
  python benchmarks/lspec_run.py --dataset $D --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag reg1228 >> $L 2>&1 < /dev/null
  echo "DONE $D $(date)" >> $L
done

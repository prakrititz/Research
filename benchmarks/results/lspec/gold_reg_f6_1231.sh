#!/bin/bash
# Strict gold regression (free, no model, no --fitted) of framework F6 (F5 + running extremum, closest pair, chunks and substring
# tactics) on HumanEval, classic and Verina. lemmas.py changed, so the verdict cache is cold. Resumes by tag. 30 min per task.
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
R=benchmarks/results/lspec
for D in humaneval classic verina; do
  L=$R/log_gold_f6_${D}_1231.txt
  echo "start $(date) prover $(git rev-parse --short HEAD) dirty: $(git status --porcelain FormalLLM benchmarks/*.py | wc -l)" >> $L
  python benchmarks/lspec_run.py --dataset $D --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag f6_1231 >> $L 2>&1 < /dev/null
  echo "DONE $D $(date)" >> $L
done

#!/bin/bash
# fix_then_infer.sh TASK [MAX_USD] : after a prover fix for TASK, replay its saved GPT-5.4 replies (no model calls);
# if that does not solve it, run GPT-5.4 on TASK alone under a hard cap (owner 12-18: fix one gap, then infer)
T=$1; CAP=${2:-1.5}; R=benchmarks/results/lspec; L=$R/log_fix_$T.txt; SRC=${3:-g54_1218}; TAG=${4:-fx1218}
python benchmarks/lspec_run.py --dataset verina --only $T --model replay-run:$R/run_verina_openai-gpt-5.4_ex2cross_fitted_${SRC}_joint.jsonl --tag $TAG --task-timeout 3600 >> $L 2>&1
if grep -q "$T .*verified=True" $L; then echo "SOLVED BY REPLAY $T" >> $L; exit 0; fi
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus)
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4 --workflow joint --examples 2 --pool cross --fitted --tag $TAG --max-usd $CAP --paid-ok --only $T >> $L 2>&1
grep -q "$T .*verified=True" $L && echo "SOLVED BY INFERENCE $T" >> $L || echo "NOT SOLVED $T" >> $L

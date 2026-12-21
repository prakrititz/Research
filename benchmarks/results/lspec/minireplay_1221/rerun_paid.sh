#!/bin/bash
# OPTIONAL, PAID, ONLY AFTER THE OWNER SAYS GO: GPT-5.4 mini, L_spec joint, on the tasks still failing after replay.sh
# (still_failing.txt). Owner's own key (../.api), hard cap USD 1.50, 30 minutes per task, same settings as mini's
# earlier Verina runs (no --fitted, --examples 2 --pool cross).
R=benchmarks/results/lspec; D=$R/minireplay_1221
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) prover $(git rev-parse --short HEAD)" >> $D/log_paid.txt
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag mini42_1222 --max-usd 1.50 --paid-ok --task-timeout 1800 --only $(cat $D/still_failing.txt) \
  >> $D/log_paid.txt 2>&1 < /dev/null
echo "DONE $(date)" >> $D/log_paid.txt

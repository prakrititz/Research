#!/bin/bash
# Re-check GPT-5.4's he3_1221 replies on he_001 (no model calls) after the balanced-groups step lemmas for its invariant
R=benchmarks/results/lspec; export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model replay-run:$R/run_humaneval_openai-gpt-5.4_ex2cross_he3_1221_joint.jsonl \
  --tag rg54e_1221 --task-timeout 3600 --only he_001_separate_paren_groups > $R/log_replay_he001_1221.txt 2>&1
echo DONE >> $R/log_replay_he001_1221.txt

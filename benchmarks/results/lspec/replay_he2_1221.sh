#!/bin/bash
# Re-check GPT-5.4's he3_1221 replies (no model calls) on he_025 and he_071 after the trial-division and sqrt-if fixes
R=benchmarks/results/lspec; export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
python benchmarks/lspec_run.py --dataset humaneval --model replay-run:$R/run_humaneval_openai-gpt-5.4_ex2cross_he3_1221_joint.jsonl \
  --tag rg54d_1221 --task-timeout 2400 --only he_071_triangle_area he_025_factorize > $R/log_replay_he2_1221.txt 2>&1
echo DONE >> $R/log_replay_he2_1221.txt

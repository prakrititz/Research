#!/bin/bash
# replay4_1224.sh: after the 12-24 prover fixes (strict gold full), replay the latest saved replies for the 4 Verina
# tasks no model has solved (advanced_58/62/67, basic_27) on the current prover. No model calls, no --fitted.
cd "$(dirname "$0")/../../.."
export PYTHONIOENCODING=utf-8
R=benchmarks/results/lspec; L=$R/log_replay4_1224.txt
echo "START $(date) prover $(git rev-parse HEAD)" >> $L
run() { python benchmarks/lspec_run.py --dataset verina --only $2 --model replay-run:$R/$1 --tag $3 --task-timeout 3600 >> $L 2>&1; }
run run_verina_openai-gpt-5.4_ex2cross_fitted_g54_1218_joint.jsonl "verina_advanced_58 verina_advanced_62 verina_advanced_67 verina_basic_27" rp4g54_1224
run run_verina_openai-gpt-5.4_ex2cross_fitted_fx1220d_joint.jsonl "verina_basic_27" rp4fx_1224
run run_verina_openai-gpt-5.4-mini_ex2cross_mini38_1223_joint.jsonl "verina_advanced_58 verina_advanced_62 verina_advanced_67" rp4m38_1224
run run_verina_openai-gpt-5.4-mini_ex2cross_mini13_1223_joint.jsonl "verina_basic_27" rp4m13_1224
echo "DONE $(date)" >> $L

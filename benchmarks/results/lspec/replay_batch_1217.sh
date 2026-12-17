#!/bin/bash
# replay saved model replies on the unsolved Verina tasks after the 12-17 prover/session fixes (no model calls)
R=benchmarks/results/lspec
run() { python benchmarks/lspec_run.py --dataset verina --only $2 --model replay-run:$R/run_verina_$1_joint.jsonl --tag $3 --task-timeout 1800 >> $R/log_verina_replay_1217.txt 2>&1; }
run openai-gpt-5.4_ex2cross_fitted_g54_1201 "verina_advanced_10 verina_advanced_12 verina_advanced_58 verina_advanced_67" r1201
run openai-gpt-5.4_ex2cross_fitted_g54_1209 "verina_advanced_12 verina_advanced_58 verina_advanced_67" r1209
run openai-gpt-5.4-mini_ex2cross_fitted_v2fit1129 "verina_advanced_12 verina_advanced_78 verina_basic_102 verina_basic_27" r1129
run openai-gpt-5.4-mini_ex2cross_v2new1130 "verina_advanced_67 verina_basic_69" r1130
run openai-gpt-oss-120b_ex2cross_v2 "verina_advanced_10 verina_advanced_58 verina_advanced_8 verina_advanced_62" ross
echo BATCH DONE >> $R/log_verina_replay_1217.txt

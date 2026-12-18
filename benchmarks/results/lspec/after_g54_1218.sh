#!/bin/bash
# after the g54_1218 paid run: strict gold on the newly fixed tasks, then replay its replies (no model calls)
R=benchmarks/results/lspec
L=$R/log_after_1218.txt
python benchmarks/lspec_run.py --dataset humaneval --only he_025_factorize --model gold --attempts 1 --retractions 0 --tag fix1218 >> $L 2>&1
python benchmarks/lspec_run.py --dataset verina --only verina_advanced_10 --model gold --attempts 1 --retractions 0 --tag fix1218 >> $L 2>&1
python benchmarks/lspec_run.py --dataset verina --only verina_advanced_10 verina_advanced_52 verina_advanced_62 verina_advanced_67 --model replay-run:$R/run_verina_openai-gpt-5.4_ex2cross_fitted_g54_1218_joint.jsonl --tag r1218 --task-timeout 3600 >> $L 2>&1
echo BATCH DONE >> $L

#!/bin/bash
# Resume the strict gold regression of framework F6 (42acf9c): the rest of Verina, then he_103 (cut off by the laptop sleeping on
# 2026-12-31). Free, no model. The PC is kept awake only while this script runs.
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
R=benchmarks/results/lspec; L=$R/log_gold_f6_verina_1231.txt; H=$R/log_gold_f6_he103_1231.txt
python -c "
import ctypes, os, sys, time
ctypes.windll.kernel32.SetThreadExecutionState(0x80000001)
while not os.path.exists(sys.argv[1]): time.sleep(10)
" $R/awake_f6.stop & 
echo "resume $(date) prover $(git rev-parse --short HEAD) dirty: $(git status --porcelain FormalLLM benchmarks/*.py | wc -l)" >> $L
python benchmarks/lspec_run.py --dataset verina --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag f6_1231 >> $L 2>&1 < /dev/null
echo "DONE verina $(date)" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model gold --attempts 1 --retractions 0 --task-timeout 1800 --tag f6he103_1231 --only he_103_rounded_avg > $H 2>&1 < /dev/null
touch $R/awake_f6.stop; wait; rm -f $R/awake_f6.stop

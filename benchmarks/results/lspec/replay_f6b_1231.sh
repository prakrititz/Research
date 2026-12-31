#!/bin/bash
# gpt-4.1's saved F5 answers for he_009 and he_020 on the updated prover (F6): no model calls. Run from the repository root.
rp() { tag=$1; shift; python -u benchmarks/lspec_run.py --dataset humaneval --model "replay-run:benchmarks/results/lspec/run_humaneval_openai-gpt-4.1-2025-04-14_ex2cross_${tag}_joint.jsonl" --workflow joint --task-timeout 1800 --file-check each --tag "f6b$tag" --only "$@"; }
rp gpt41f5full_1230 he_009_rolling_max he_020_find_closest_elements
rp gpt41f5p2_1230 he_009_rolling_max

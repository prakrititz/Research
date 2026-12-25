#!/bin/bash
# PAID, owner's standing go-ahead 2026-12-24 (work alone two days; "we don't want to do brute force", 12-24): third
# no-brute-force re-run, after eff9_1225, on the 4 tasks still without an efficient verified program (he_076 and
# advanced_14 were solved by replaying eff9's replies after the prover fixes), now that a value loop returning a number
# is refused too and the prover closes a case on `Nat.Prime n` against trial division. 
# GPT-5.4 mini, L_spec joint, on the prover with the new efficient functions, their
# tactics and the SEARCH_FACTS hints. Same settings as mini's runs (no --fitted, --examples 2 --pool cross); prof key;
# cap USD 0.70 in all.
R=benchmarks/results/lspec
export OPENAI_API_KEY=$(tr -d '\r\n ' < ../.api_nus) FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
L=$R/log_eff4_mini_1225.txt
echo "start $(date) prover $(git rev-parse --short HEAD) (+ uncommitted: $(git status --short FormalLLM | wc -l) files)" >> $L
python benchmarks/lspec_run.py --dataset humaneval --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff4_1225 --max-usd 0.40 --paid-ok --task-timeout 1800 --only he_059_largest_prime_factor he_077_iscube he_150_x_or_y >> $L 2>&1 < /dev/null
python benchmarks/lspec_run.py --dataset verina --model openai:gpt-5.4-mini --workflow joint --examples 2 --pool cross \
  --tag eff4_1225 --max-usd 0.30 --paid-ok --task-timeout 1800 --only verina_advanced_23 >> $L 2>&1 < /dev/null
echo "DONE $(date)" >> $L

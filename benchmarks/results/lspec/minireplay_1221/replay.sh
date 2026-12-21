#!/bin/bash
# Free re-check (no model calls) of GPT-5.4 mini's saved Verina replies for the 42 tasks mini alone has not verified
# without task-specific lemmas, on the current prover. One group per source run (sources.txt: FILE TASK...).
# A group whose results file already has a row for every one of its tasks is skipped, so the script can be re-run
# after an interruption. Run from the clone's root: bash benchmarks/results/lspec/minireplay_1221/replay.sh
R=benchmarks/results/lspec; D=$R/minireplay_1221
export FORMALLLM_LEAN_STANDBY=0 PYTHONIOENCODING=utf-8
echo "start $(date) prover $(git rev-parse --short HEAD)" >> $D/log.txt
k=0
while read -r src tasks; do
  [ -z "$src" ] && continue
  k=$((k + 1)); tag="mrp${k}_1221"
  out="$R/run_verina_replay-run_${tag}_joint.jsonl"
  if [ -f "$out" ] && python - "$out" $tasks <<'PY'
import json, sys
done = {json.loads(l)["id"] for l in open(sys.argv[1], encoding="utf-8") if l.strip()}
sys.exit(0 if set(sys.argv[2:]) <= done else 1)
PY
  then echo "skip $tag (done)" >> $D/log.txt; continue; fi
  echo "group $tag: $src: $tasks ($(date))" >> $D/log.txt
  python benchmarks/lspec_run.py --dataset verina --model "replay-run:$R/$src" --tag "$tag" \
    --task-timeout 2400 --only $tasks >> $D/log.txt 2>&1 < /dev/null
done < $D/sources.txt
python $D/count.py >> $D/log.txt 2>&1
echo "DONE $(date)" >> $D/log.txt

"""Mini alone on Verina (L_spec joint) after the free re-check: 135 verified without task-specific lemmas before it,
plus every task of sources.txt whose replay row is verified. Writes still_failing.txt (input for the optional paid run)."""
import glob, json, os
D = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(D)
tasks = [t for line in open(os.path.join(D, "sources.txt")) for t in line.split()[1:]]
ok = set()
for f in glob.glob(os.path.join(R, "run_verina_replay-run_mrp*_1221_joint.jsonl")):
    for line in open(f, encoding="utf-8"):
        if line.strip():
            r = json.loads(line)
            if r.get("verified"):
                ok.add(r["id"])
new = sorted(set(tasks) & ok)
left = sorted(set(tasks) - ok)
open(os.path.join(D, "still_failing.txt"), "w").write(" ".join(left) + "\n")
print(f"replay verified {len(new)}/{len(tasks)}: {new}")
print(f"mini alone, Verina, no task-specific lemmas: {135 + len(new)}/177; still failing: {len(left)}")

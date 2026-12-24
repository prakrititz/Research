r"""Speed test: does a verified program run on a large input? Lean proves a program correct, not fast; a program that
lists every subsequence is proved at once (it is the specification) and takes 2^n steps (2026-12-23: 11 of the 173
verified Verina programs). This reports, for each verified program, whether it finishes on a large input.

    python benchmarks/lspec_speed.py --dataset verina --only verina_advanced_33 ...   # every verified program of these
    python benchmarks/lspec_speed.py --dataset verina --runs run_a.jsonl run_b.jsonl    # the programs of these runs

For each program: its verified file (``verified/<run>/<task>.lean``, as the fresh-process check compiled it) plus one
``#eval`` of the function on an input of ``--size`` elements (lists, arrays and strings of that length, numbers equal to
it; pseudo-random, the same every time). The file is compiled in its own Lean process; the evaluation is timed from a
clock inside Lean (the call on its own thread). **fast**: it finished within ``--limit`` seconds. **slow**: it did not
(Lean stops itself at the limit; the process is also stopped above ``--max-gb`` of memory, so a 2^n enumeration cannot
exhaust the machine).
**n/a**: the input could not be built for the parameter types, or the precondition could not be shown for it.

Output: ``benchmarks/results/lspec/speed_<dataset><_tag>.jsonl``, one row per program."""
import argparse
import glob
import json
import os
import re
import subprocess
import sys
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
LSPEC = os.path.join(ROOT, "benchmarks", "results", "lspec")


def values(typ: str, n: int, seed: int, number=None):
    """Lean source of a pseudo-random value of type ``typ`` with ``n`` elements (or equal to ``number``, default ``n``);
    None if unknown."""
    num = n if number is None else number
    ints = [((i * 7919 + seed * 104729 + 13) % 101) - 50 for i in range(n)]
    t = typ.strip()
    if t in ("Nat", "ℕ"):
        return str(num)
    if t in ("Int", "ℤ"):
        return str(num)
    m = re.fullmatch(r"(List|Array) (Int|ℤ|Nat|ℕ|Char|String|Bool)", t)
    if t == "String" or (m and m.group(2) == "Char"):
        chars = "".join("abcde"[(i * 31 + seed * 7) % 5] for i in range(n))
        if t == "String":
            return json.dumps(chars)
        body = ", ".join(f"'{c}'" for c in chars)
    elif m:
        elem = m.group(2)
        if elem in ("Int", "ℤ"):
            body = ", ".join(str(v) for v in ints)
        elif elem in ("Nat", "ℕ"):
            body = ", ".join(str(abs(v)) for v in ints)
        elif elem == "Bool":
            body = ", ".join("true" if v % 2 else "false" for v in ints)
        else:
            body = ", ".join(json.dumps("abcde"[(i * 31 + seed) % 5] * 3) for i in range(n))
    else:
        return None
    return f"#[{body}]" if t.startswith("Array") else f"[{body}]"


def speed_file(task, source: str, n: int, limit: float, number=None):
    args = []
    for k, (name, typ) in enumerate(task.params):
        v = values(typ, n, k + 1, number)
        if v is None:
            return None
        args.append(f"({v} : {typ})")
    proof = task.proof_arg("(by first | trivial | decide | simp | (simp; decide) | omega)")
    call = f"{task.name} {' '.join(args)}{proof}"
    # the tests and axiom checks of the verified file are dropped (only the definitions are needed). Lean prints its
    # messages at the end when its output is a pipe, so the time is taken inside Lean: the call runs on its own thread
    # (closed-term extraction off, or the compiler computes it before the clock starts) and Lean exits once the limit
    # has passed. ``#eval!``: the program runs even if a proof in an old certificate no longer checks on this Lean
    body = "\n".join(l for l in source.splitlines() if not l.startswith("#eval") and not l.startswith("#print"))
    return (body + "\n\nset_option compiler.extract_closed false in\n"
            "def speedProbe : IO Unit := do\n"
            "  let t0 ← IO.monoMsNow\n"
            f"  let job ← IO.asTask (prio := .dedicated) (IO.lazyPure (fun _ => (toString ({call})).length))\n"
            f"  while !(← IO.hasFinished job) && (← IO.monoMsNow) - t0 < {int(limit * 1000)} do\n"
            "    IO.sleep 20\n"
            "  if (← IO.hasFinished job) then\n"
            "    IO.println s!\"SPEED_DONE {(← IO.monoMsNow) - t0}\"\n"
            "  else\n"
            "    IO.println s!\"SPEED_TIMEOUT {(← IO.monoMsNow) - t0}\"\n"
            "    (← IO.getStdout).flush\n"
            "    IO.Process.exit 3\n"
            "#eval! speedProbe\n")


def run_one(path: str, limit: float, max_gb: float, total: float):
    """Compile the speed file in its own Lean process; stop it past ``total`` seconds or ``max_gb`` of memory."""
    import psutil
    from FormalLLM.lean.session import Toolchain, short_path
    tool = Toolchain()
    proc = subprocess.Popen(tool.command("lean", short_path(path)), cwd=short_path(tool.project), env=tool.env(),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf8")
    lines = []
    reader = threading.Thread(target=lambda: lines.extend(proc.stdout), daemon=True)
    reader.start()
    began, stopped, peak = time.time(), None, 0.0
    while proc.poll() is None:
        time.sleep(0.25)
        try:
            p = psutil.Process(proc.pid)
            mem = sum(c.memory_info().rss for c in [p] + p.children(recursive=True)) / 2 ** 30
        except psutil.Error:
            mem = 0.0
        peak = max(peak, mem)
        if mem > max_gb:
            stopped = "slow (memory)"
        elif time.time() - began > total:
            stopped = "error (time)"
        if stopped:
            try:
                for c in psutil.Process(proc.pid).children(recursive=True):
                    c.kill()
            except psutil.Error:
                pass
            proc.kill()
            break
    reader.join(timeout=5)
    out = "".join(lines)
    done, late = re.search(r"SPEED_DONE (\d+)", out), re.search(r"SPEED_TIMEOUT (\d+)", out)
    if done:
        verdict, ms = ("fast" if int(done.group(1)) <= limit * 1000 else "slow"), int(done.group(1))
    elif late or proc.returncode == 3:              # Lean's own stop at the limit (its message is lost on exit)
        verdict, ms = "slow", int(late.group(1)) if late else int(limit * 1000)
    else:
        errors = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
        verdict, ms = stopped or "n/a (" + (re.split(r": error[^:]*:", errors[0], maxsplit=1)[-1].strip()[:80] if errors else "no result") + ")", None
    return {"verdict": verdict, "eval_seconds": ms / 1000 if ms is not None else None, "peak_gb": round(peak, 2),
            "total_seconds": round(time.time() - began, 1)}


def programs(dataset: str, runs, only):
    """(task id, run name, verified file) of every verified program of the given runs (default: every model run)."""
    files = runs or [os.path.basename(f) for f in glob.glob(os.path.join(LSPEC, f"run_{dataset}_*.jsonl"))
                     if "_gold" not in os.path.basename(f)]
    seen = set()
    # newest run first (with --first-fast, a task's newest verified program is tried first)
    for f in sorted(files, key=lambda f: -os.path.getmtime(f if os.path.isabs(f) else os.path.join(LSPEC, f))):
        path = f if os.path.isabs(f) else os.path.join(LSPEC, f)
        name = os.path.basename(path)[4:-6]
        for line in open(path, encoding="utf8"):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if not r.get("verified") or (only and r["id"] not in only):
                continue
            cert = os.path.join(LSPEC, "verified", name, r["id"] + ".lean")
            if not os.path.exists(cert):
                cert = os.path.join(LSPEC, "verified", r["id"] + ".lean")
            if os.path.exists(cert) and (r["id"], cert) not in seen:
                seen.add((r["id"], cert))
                yield r["id"], name, cert


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dataset", required=True, choices=["humaneval", "classic", "verina"])
    ap.add_argument("--runs", nargs="*", help="run_*.jsonl files (default: every model run of the dataset)")
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--files", nargs="*", help="verified .lean files to test directly (task id from the file name)")
    ap.add_argument("--baseline", nargs="*", help="plain-call results (benchmarks/results/<dataset>/baseline_*.jsonl): "
                    "test their programs that passed every test (with --only: of those tasks)")
    ap.add_argument("--size", type=int, default=60)
    ap.add_argument("--number", type=int, default=None,
                    help="value of Nat and Int parameters (default: --size); a large one (10^9) shows a loop over every "
                         "value up to the input (pseudo-polynomial: fast for 60, slow for 10^9)")
    ap.add_argument("--limit", type=float, default=5.0, help="seconds the evaluation may take")
    ap.add_argument("--max-gb", type=float, default=9.0, help="memory the Lean process may hold (Mathlib loaded: ~4 GB)")
    ap.add_argument("--total", type=float, default=1200.0, help="seconds for the whole file (compile and evaluation)")
    ap.add_argument("--first-fast", action="store_true",
                    help="per task, stop at its first fast program (newest run first): is there a verified fast program?")
    ap.add_argument("--tag", default="")
    args = ap.parse_args()
    from FormalLLM.lean.dataset import get
    from FormalLLM.lean.evaluate import candidate_source, task_source
    ds = get(args.dataset)
    scratch = os.path.join(LSPEC, "speed_files")
    os.makedirs(scratch, exist_ok=True)
    if args.baseline:                          # a plain call's program, in the task's file as the baseline compiled it
        todo = []
        for f in args.baseline:
            for line in open(f, encoding="utf8"):
                r = json.loads(line)
                # values are strings in these files; a program that did not compile has "0" of "0" tests
                if (args.only and r["task"] not in args.only) or str(r.get("compiles")) != "True" \
                        or int(r.get("tests") or 0) == 0 or str(r.get("passed")) != str(r.get("tests")):
                    continue
                task = ds.load(r["task"])
                path = os.path.join(scratch, f"{r['task']}__{os.path.basename(f)[:-6]}_src.lean")
                # exactly as the baseline scored it (evaluate.score_code): the task's file with the program in its code
                # region, the reference code_aux kept unless the reply wrote its own helpers, Verina's compat prelude
                source = candidate_source(task_source(task), r["code"], r.get("aux", ""), task.compat)
                source = re.sub(r"(?m)^#(eval|print)\b.*$", "", source)
                open(path, "w", encoding="utf8", newline="\n").write("import Mathlib\n" + source)
                todo.append((r["task"], os.path.basename(f)[:-6], path))
    elif args.files:
        todo = [(os.path.basename(f)[:-5], "file", f) for f in args.files]
    else:
        todo = list(programs(args.dataset, args.runs, args.only))
    out_path = os.path.join(LSPEC, f"speed_{args.dataset}{'_' + args.tag if args.tag else ''}.jsonl")
    done = set()
    if os.path.exists(out_path):                 # resume: skip programs already measured
        for line in open(out_path, encoding="utf8"):
            r = json.loads(line)
            done.add((r["id"], r["file"]))
            if args.first_fast and r.get("verdict") == "fast":
                done.add((r["id"], "*"))
    with open(out_path, "a", encoding="utf8") as out:
        for task_id, run, cert in todo:
            rel = os.path.relpath(cert, ROOT).replace("\\", "/")
            if (task_id, rel) in done or (task_id, "*") in done:
                continue
            task = ds.load(task_id)
            text = speed_file(task, open(cert, encoding="utf8").read(), args.size, args.limit, args.number)
            row = {"id": task_id, "run": run, "file": os.path.relpath(cert, ROOT).replace("\\", "/"), "size": args.size, "number": args.number,
                   "limit": args.limit}
            if text is None:
                row.update(verdict="n/a (parameter types)", params=task.params)
            else:
                path = os.path.join(scratch, f"{task_id}__{run}.lean")
                open(path, "w", encoding="utf8", newline="\n").write(text)
                row.update(run_one(path, args.limit, args.max_gb, args.total))
            out.write(json.dumps(row, ensure_ascii=False) + "\n")
            out.flush()
            if args.first_fast and row["verdict"] == "fast":
                done.add((task_id, "*"))
            print(f"{task_id:30s} {run[:55]:55s} {row['verdict']:14s} eval={row.get('eval_seconds')} "
                  f"peak={row.get('peak_gb')}GB", flush=True)


if __name__ == "__main__":
    main()

"""One fresh pass of gpt-4.1 and then of GPT-5.4 over all 162 HumanEval tasks on framework F6 (42acf9c), same settings as the F5
passes (owner approved 2027-01-01; prof key; cap USD 9 per model over all rounds). Both scores are reported whatever they are.

Replaces onepass_f6_0101.sh, whose first round was spoiled by the laptop running on battery and entering standby (task limits are
wall-clock). This runner starts a round only on mains power and ends it when power is lost for a minute or the PC was suspended: the
task in progress has no row yet and runs again from the start; finished tasks are kept. Rows cut off by the network are run again.
Run from anywhere: python benchmarks/results/lspec/onepass_f6_0101.py [--check]. Rerun to resume."""
import ctypes, datetime, json, os, re, subprocess, sys, time, urllib.error, urllib.request

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
os.chdir(ROOT)
FRAMEWORK, CAP, R = "42acf9c", 9.0, "benchmarks/results/lspec/"
MODELS = [("gpt-4.1-2025-04-14", "gpt41f6_0101"), ("gpt-5.4", "g54f6_0101")]
PROVER = ["--", "FormalLLM", ":(glob)benchmarks/*.py"]


class Power(ctypes.Structure):
    _fields_ = [("ac", ctypes.c_ubyte), ("flag", ctypes.c_ubyte), ("percent", ctypes.c_ubyte), ("saver", ctypes.c_ubyte),
                ("life", ctypes.c_ulong), ("full", ctypes.c_ulong)]


def on_mains():
    status = Power()
    return not ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(status)) or status.ac != 0


def online():
    try:
        urllib.request.urlopen("https://api.openai.com/v1/models", timeout=15)
    except urllib.error.HTTPError:
        return True                                  # it answered (no key sent)
    except Exception:
        return False
    return True


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout.strip()


def same_framework():
    return not git("status", "--porcelain", *PROVER) and not git("diff", "--name-only", FRAMEWORK, "HEAD", *PROVER)


def spent(log):
    total = last = 0.0
    if os.path.exists(log):
        for line in open(log, encoding="utf8", errors="replace"):
            if line.startswith("start "):
                total, last = total + last, 0.0
            found = re.search(r"Cumulative Total: \$([0-9.]+)", line)
            if found:
                last = float(found.group(1))
    return total + last


def set_aside_network_rows(out):
    """Rows cut off by the network move to a side file, so that the tasks run again."""
    if not os.path.exists(out):
        return 0
    lines = [l for l in open(out, encoding="utf8") if l.strip()]
    cut = [l for l in lines if json.loads(l)["outcome"] == "NETWORK"]
    if cut:
        open(out.replace(".jsonl", "_cut.jsonl.txt"), "a", encoding="utf8").writelines(cut)
        open(out, "w", encoding="utf8").writelines(l for l in lines if l not in cut)
    return len(cut)


def note(log, text):
    with open(log, "a", encoding="utf8") as handle:
        handle.write(f"{text} {datetime.datetime.now():%Y-%m-%d %H:%M:%S}\n")


def one_round(model, tag, log, left):
    """Returns "finished", "interrupted" or an exit code text."""
    key = open("../.api_nus", encoding="utf8").read().strip()
    env = {**os.environ, "OPENAI_API_KEY": key, "FORMALLLM_LEAN_STANDBY": "0", "PYTHONIOENCODING": "utf-8"}
    command = [sys.executable, "-u", "benchmarks/lspec_run.py", "--dataset", "humaneval", "--model", f"openai:{model}", "--workflow",
               "joint", "--examples", "2", "--pool", "cross", "--tag", tag, "--max-usd", f"{left:.2f}", "--paid-ok", "--task-timeout", "1800"]
    with open(log, "a", encoding="utf8") as handle:
        run = subprocess.Popen(command, stdout=handle, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, env=env)
    seen, battery = time.time(), 0.0
    while run.poll() is None:
        time.sleep(5)
        now = time.time()
        gap, seen = now - seen, now
        battery = 0.0 if on_mains() else battery + gap
        if gap > 60 or battery > 60:
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(run.pid)], capture_output=True)
            run.wait()
            note(log, f"interrupted: {'suspended for %.0f s' % gap if gap > 60 else 'no mains power'}; the task in progress runs again")
            return "interrupted"
    return "finished" if run.returncode == 0 else f"exit code {run.returncode}"


def main():
    if not same_framework():
        raise SystemExit(f"the framework differs from {FRAMEWORK}")
    if "--check" in sys.argv:
        print("framework ok; mains", on_mains(), "; online", online(), "; spent", {t: round(spent(f'{R}log_{t}.txt'), 2) for _, t in MODELS})
        return
    ctypes.windll.kernel32.SetThreadExecutionState(0x80000003)          # system and display stay on while this runs
    for model, tag in MODELS:
        log, out = f"{R}log_{tag}.txt", f"{R}run_humaneval_openai-{model}_ex2cross_{tag}_joint.jsonl"
        while True:
            set_aside_network_rows(out)
            left = CAP - spent(log)
            if left < 0.05:
                note(log, f"cap reached: USD {left:.2f} left")
                break
            if not (on_mains() and online()):
                note(log, "waiting for mains power and the network")
                while not (on_mains() and online()):
                    time.sleep(20)
            if not same_framework():
                raise SystemExit("the framework changed during the run")
            note(log, f"start {model}, all HumanEval minus the finished ones, USD {left:.2f} of {CAP:.2f} left, framework {FRAMEWORK}")
            result = one_round(model, tag, log, left)
            if result.startswith("exit"):
                note(log, result)
                raise SystemExit(f"{tag}: {result}")
            if result == "finished" and not any('"outcome": "NETWORK"' in l for l in open(out, encoding="utf8")):
                break
        note(log, "DONE")


if __name__ == "__main__":
    main()

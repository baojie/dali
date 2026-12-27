"""Where each timed-out ontology spends its 180 s, and whether the seed changes solvable ones."""
import json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
code = Path.cwd()
sys.path.insert(0, str(code / "scripts"))
import ore
files = Path("data/ore2015/pool_sample/files").resolve()

def run(n, env, limit=180):
    task = json.dumps(ore.task(files / n)) + "\n"
    t = time.monotonic()
    p = subprocess.Popen(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                          "timeout", str(limit), str(code / ".lake/build/bin/daliowl")],
                         stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True,
                         env={**os.environ, **env})
    threading.Thread(target=lambda: (p.stdin.write(task), p.stdin.close()), daemon=True).start()
    lines = [(time.monotonic() - t, l.rstrip("\n")) for l in p.stderr]
    p.wait()
    return p.returncode, time.monotonic() - t, lines

def traced(n):
    rc, secs, lines = run(n, {"DALI_TRACE": "1"})
    (code / "trace").mkdir(exist_ok=True)
    (code / "trace" / n).write_text("".join(f"{a:.2f}\t{l}\n" for a, l in lines))
    tests = [(a, l) for a, l in lines if l.startswith("T ")]
    ready = next((a for a, l in tests if l == "T ready"), None)
    kinds = [l.split("\t")[0] for _, l in tests]
    # seconds spent in each test: until the next line, or until the kill
    spent = sorted(((b - a, l) for (a, l), b in zip(tests, [a for a, _ in tests[1:]] + [secs]) if l != "T ready"), reverse=True)
    last = f"{secs - tests[-1][0]:.0f}s in [{tests[-1][1]}]" if tests else "no test reached"
    return (n, rc, f"ready={ready and round(ready)}", f"sat={kinds.count('T sat')} sub={kinds.count('T sub')} group={kinds.count('T group')}",
            "last: " + last, "over10s=%d sum=%.0f" % (sum(d > 10 for d, _ in spent), sum(d for d, _ in spent if d > 10)))

def seeded(n):
    return n, ["%.1f" % run(n, {"DALI_SEED": str(s)}, 300)[1] for s in range(6)]

names = [l.split("\t")[1].strip() for l in (code / "timeouts.tsv").read_text().splitlines() if l.strip()]
with ThreadPoolExecutor(30) as pool:
    solv = [pool.submit(seeded, f"ore_ont_{x}.owl") for x in ["8941", "8999", "148", "13912"]]
    for r in pool.map(traced, names):
        print(*r, sep="\t", flush=True)
    for f in solv:
        print("seeds", *f.result(), flush=True)

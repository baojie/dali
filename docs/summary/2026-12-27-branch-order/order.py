"""Each timed-out ontology with many seeded branch orders (DALI_SEED; 0 is the normal order)."""
import hashlib, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
code = Path.cwd()
sys.path.insert(0, str(code / "scripts"))
import ore
files = Path("data/ore2015/pool_sample/files").resolve()
names = [l.split("\t")[1].strip() for l in (code / "timeouts.tsv").read_text().splitlines() if l.strip()]
tasks = {}
for n in names:
    tasks[n] = json.dumps(ore.task(files / n)) + "\n"

def run(job):
    n, seed = job
    t = time.monotonic()
    try:
        r = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                            str(code / ".lake/build/bin/daliowl")], input=tasks[n], capture_output=True, text=True,
                           timeout=180, env={**os.environ, "DALI_SEED": str(seed)})
    except subprocess.TimeoutExpired:
        return n, seed, "timeout", time.monotonic() - t, "-", 0
    ok = r.returncode == 0
    return (n, seed, "ok" if ok else f"exit{r.returncode}", time.monotonic() - t,
            hashlib.md5(r.stdout.encode()).hexdigest()[:8] if ok else "-",
            r.stdout.count("unknown\t"))

with ThreadPoolExecutor(32) as pool, open(code / "order.tsv", "w") as out:
    # seeds in the outer loop, so that partial results already cover every ontology
    for n, seed, st, secs, h, unk in pool.map(run, [(n, s) for s in range(25) for n in names]):
        print(n, seed, st, f"{secs:.2f}", h, unk, sep="\t", file=out, flush=True)
print("ALLDONE")

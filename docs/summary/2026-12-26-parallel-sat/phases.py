"""Time the phases of classification from the markers on stderr."""
import subprocess, sys, time, pathlib, threading
binary, limit = sys.argv[1], float(sys.argv[2])
for task in sys.argv[3:]:
    start = time.monotonic()
    p = subprocess.Popen([binary], stdin=open(task), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    marks, stats, out = [], [""], []
    def err():
        for line in p.stderr:
            if "@" in line: marks.append((line.strip().split("@")[-1], time.monotonic() - start))
            if "stats:" in line: stats[0] = line.strip().split("stats: ")[-1]
    t = threading.Thread(target=err); t.start()
    o = threading.Thread(target=lambda: out.append(p.stdout.read())); o.start()
    try: p.wait(limit)
    except subprocess.TimeoutExpired: p.kill(); p.wait()
    t.join(); o.join()
    total = time.monotonic() - start
    name = pathlib.Path(task).stem
    seq = marks + [("exit" if p.returncode == 0 else "killed", total)]
    spans, prev, at = [], "load", 0.0
    for m, when in seq:
        spans.append(f"{prev}={when - at:.1f}"); prev, at = m, when
    print(f"{name}\ttotal={total:.1f}\t" + " ".join(spans) + "\t" + stats[0], flush=True)

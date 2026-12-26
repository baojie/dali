"""N independent single-threaded processes at once: does a task slow down without any shared memory?"""
import os, pathlib, subprocess, sys, time, threading
env = dict(os.environ, DALI_BATCH="1", DALI_PERSIST="1", LEAN_NUM_THREADS="1")
for task in sys.argv[1:]:
    for n in (1, 8, 32):
        res = []
        def one():
            start = time.monotonic()
            p = subprocess.Popen(["./daliowl.par"], stdin=open(task), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, env=env)
            marks = {}
            for line in p.stderr:
                if "@" in line: marks[line.strip().split("@")[-1]] = time.monotonic() - start
            p.wait(); res.append(marks["r"] - marks["p1"])
        ts = [threading.Thread(target=one) for _ in range(n)]
        [t.start() for t in ts]; [t.join() for t in ts]
        res.sort()
        print(f"{pathlib.Path(task).stem}\tprocesses={n}\tp1 median={res[n//2]:.2f} min={res[0]:.2f} max={res[-1]:.2f}", flush=True)

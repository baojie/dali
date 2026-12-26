"""Split the satisfiability phase into its costs.  usage: breakdown.py BATCH task..."""
import os, pathlib, subprocess, sys, time
B = int(sys.argv[1])
env = dict(os.environ, DALI_BATCH=str(B), DALI_PERSIST="1", LEAN_NUM_THREADS=str(B))
prefix = os.environ.get("PIN", "").split()
for task in sys.argv[2:]:
    p = subprocess.Popen(prefix + ["./daliowl.bd"], stdin=open(task), stdout=subprocess.DEVNULL,
                         stderr=subprocess.PIPE, text=True, env=env)
    start, tasks, batches, used, marks = time.monotonic(), {}, [], set(), {}
    for line in p.stderr:
        f = line.split()
        if "@@T" in line: tasks[int(f[-3])] = (int(f[-4]), (int(f[-1]) - int(f[-2])) / 1e9, int(f[-2]), int(f[-1]))
        elif "@@B" in line: batches.append((int(f[-3]), int(f[-2]), int(f[-1])))
        elif "@@U" in line: used.add(int(f[-1]))
        elif "@" in line: marks[line.strip().split("@")[-1]] = time.monotonic() - start
    p.wait()
    p1 = marks.get("r", 0) - marks.get("p1", 0)
    work = sum(t[1] for t in tasks.values())
    useful = sum(t[1] for k, t in tasks.items() if k in used)
    longest = sum(max((t[1] for t in tasks.values() if t[0] == a), default=0) for a, _, _ in batches)
    biggest = max((t[1] for t in tasks.values()), default=0)
    print(f"{pathlib.Path(task).stem}\tB={B}\tp1={p1:.2f}\twork={work:.2f}\tuseful={useful:.2f}\t"
          f"ideal={work / B:.2f}\tsum_max={longest:.2f}\t"
          f"tasks={len(tasks)}\tused={len(used)}\tbatches={len(batches)}\tbiggest={biggest:.3f}", flush=True)

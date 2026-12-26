"""Task time distribution at batch 1, and what other schedules would give on those times."""
import heapq, os, pathlib, subprocess, sys
env = dict(os.environ, DALI_BATCH="1", DALI_PERSIST="1", LEAN_NUM_THREADS="1")
def greedy(d, w):
    h = [0.0] * w
    for x in d: heapq.heappush(h, heapq.heappop(h) + x)
    return max(h)
def batched(d, w): return sum(max(d[i:i + w]) for i in range(0, len(d), w))
for task in sys.argv[1:]:
    p = subprocess.run(["./daliowl.bd"], stdin=open(task), capture_output=True, text=True, env=env)
    d = [(int(f[-1]) - int(f[-2])) / 1e9 for f in (l.split() for l in p.stderr.splitlines() if "@@T" in l)]
    s = sorted(d, reverse=True); tot = sum(d); n = len(d)
    top1 = sum(s[:max(1, n // 100)]) / tot
    print(f"{pathlib.Path(task).stem}\tn={n}\tsum={tot:.2f}\tmedian_ms={1000*s[n//2]:.2f}\tmax_ms={1000*s[0]:.0f}\ttop1%={top1:.0%}\t>50ms={sum(x>0.05 for x in d)} holding {sum(x for x in d if x>0.05)/tot:.0%}")
    for w in (8, 32):
        print(f"    w={w}: batch barrier {batched(d,w):.2f}   dynamic {greedy(d,w):.2f}   ideal {tot/w:.2f}")

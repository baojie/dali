"""Run the DL'98 comparisons, retaining the worker's raw verdict for every tree."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys


def classify(name, output):
    lines = output.splitlines()
    match = re.search(r"entries correct (\d+)/(\d+); undecided (\d+);", lines[0])
    if not match or not lines[0].startswith(name + ": "):
        raise ValueError(f"{name}: invalid comparison")
    correct, total, unknown = map(int, match.groups())
    tag, key, expected, answer, ms, certificate = lines[1].split("\t")
    if (tag, key, expected) != ("RESULT", name, "true") or not ms.isdecimal() or not total:
        raise ValueError(f"{name}: invalid result")
    if answer in ("unsupported", "unknown") and certificate == "none":
        return answer
    if unknown or certificate != "proof+model":
        raise ValueError(f"{name}: incomplete certificate")
    if answer == "true" and correct == total:
        return "exact"
    if answer != "false" or correct >= total:
        raise ValueError(f"{name}: contradictory verdict")
    # The Lean worker emits this only after proving both directions and
    # checking every entry against the expanded alias group.
    proof = f"ERRATUM\t{name}\tchecked equivalence\t{total}/{total} after alias expansion"
    if name in ("ckb-gcis", "fss-gcis") and proof in lines[2:]:
        return "erratum"
    return "wrong"


def main(directory, timeout, jobs):
    trees = sorted(directory.glob("*.tree"))
    if len(trees) != 31 or timeout <= 0 or not 1 <= jobs <= 6:
        raise ValueError("expected 31 trees, a positive timeout and 1 to 6 workers")
    out = directory.parent / "results"
    out.mkdir(exist_ok=True)

    def run(tree):
        name = tree.stem
        path = out / (name + ".out")
        with path.open("w") as log:
            try:
                subprocess.run([".lake/build/bin/dalibench", directory, "-v", name],
                               timeout=timeout, stdout=log, stderr=subprocess.STDOUT, check=True)
            except subprocess.TimeoutExpired:
                print(f"{name}: no result within {timeout} s", file=log)
                return "timeout"
        return classify(name, path.read_text())

    with ThreadPoolExecutor(jobs) as pool:
        counts = Counter()
        for tree, status in zip(trees, pool.map(run, trees)):
            print((out / (tree.stem + ".out")).read_text().splitlines()[0], flush=True)
            counts[status] += 1
    keys = ("exact", "erratum", "wrong", "unknown", "timeout", "unsupported")
    print("DL'98 summary: " + ", ".join(f"{k}={counts[k]}" for k in keys))
    return counts["wrong"] > 0


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])))

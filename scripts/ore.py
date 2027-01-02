"""Classify ORE 2015 ontologies with Dali and compare with a reference reasoner.

Fetch the corpus with scripts/fetch-ore2015.sh. Reference hierarchies come from HermiT or ELK
through the OWL API in ROBOT's jar (scripts/Reference.java; scripts/syntaxes.sh fetches the jar):

  python3 -B scripts/ore.py reference --track el/classification --reasoner elk
  python3 -B scripts/ore.py run --track el/classification --reference elk

Each run line says whether Dali's hierarchy equals the reference: `pass`, `wrong` (with the
numbers of extra and missing subsumptions and unsatisfiable classes), `partial` (no difference
among the pairs Dali decided, some left unknown), `unknown`, `timeout`, `unsupported`,
`noref` (no reference result). The reference is another reasoner, not ground truth: a `wrong`
line is a disagreement to look into, and Dali's own answers carry proofs and checked models.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import subprocess
import time

import datatypes
import functional
import owl
import stage4
from rdfxml import OWL, TYPE, Unsupported

ROOT = Path("data/ore2015/pool_sample")
JAR = "data/tools/robot.jar"
CLASSES = "data/tools/classes"


def names_in(x, out):
    if isinstance(x, list):
        if len(x) == 2 and x[0] == "atom" and isinstance(x[1], str):
            out.add(x[1])
        for y in x:
            names_in(y, out)
    return out


def task(path):
    """The classification task: the premises and the named classes, all of them objects."""
    src = stage4.load(path, {})
    kb = functional.normalize(src, classify=True)["premises"] if isinstance(src, str) else owl.problem(src, headers="ignore")["premises"]
    names = names_in(kb, set())
    # Declared classes that no axiom uses are classes too (subclasses of whatever is equivalent to ⊤)
    if isinstance(src, str):
        names |= set(re.findall(r"Declaration\(\s*Class\(\s*<([^>]*)>\s*\)\s*\)", src))
    else:
        names |= {s for s, p, o in src if p == TYPE and o == OWL + "Class" and not owl.blank(s)}
    names = sorted(n for n in names - {OWL + "Thing", OWL + "Nothing"} if " " not in n)  # fresh reader names have spaces
    if any(datatypes.OBJECT == y for x in kb for y in x[1:]):
        # Classes contain only objects; the reasoner must not count data values as instances
        kb = kb + [["sub", ["atom", a], datatypes.OBJECT] for a in names]
    return {"premises": kb, "classify": names}


def parse(text):
    if text.strip() == "inconsistent":
        return "inconsistent", set(), set(), set()
    sub, unsat, unknown = set(), set(), set()
    for line in text.splitlines():
        f = line.split("\t")
        if f[0] == "sub":
            sub.add((f[1], f[2]))
        elif f[0] == "unsat":
            unsat.add(f[1])
        elif f[0] == "unknown":
            unknown.add(f[1])
    return "consistent", sub, unsat, unknown


def reference(args, name):
    out = Path(args.out) / args.reasoner / (name + ".tsv")
    if out.exists() and not args.rerun:
        return name, "cached"
    out.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    try:
        res = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={args.memory}",
                              "-p", "MemorySwapMax=0", "java", f"-Xmx{args.heap}", "-cp", f"{JAR}:{CLASSES}",
                              "Reference", args.reasoner, str(ROOT / "files" / name)],
                             capture_output=True, text=True, timeout=args.timeout)
    except subprocess.TimeoutExpired:
        return name, f"timeout\tms={round(1000 * (time.monotonic() - start))}"
    ms = round(1000 * (time.monotonic() - start))
    if res.returncode:
        return name, f"error\tms={ms}\t" + (res.stderr.strip().splitlines() or ["?"])[-1][:100]
    out.write_text(res.stdout)
    return name, f"done\tms={ms}"


class Crashed(Exception):
    pass


def run(args, name):
    start = time.monotonic()
    ref_path = Path(args.out) / args.reference / (name + ".tsv")
    detail = ""
    try:
        t = task(ROOT / "files" / name)
        res = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={args.memory}",
                              "-p", "MemorySwapMax=0", ".lake/build/bin/daliowl"],
                             input=json.dumps(t) + "\n", capture_output=True, text=True, timeout=args.timeout)
        if res.returncode:
            # killed by the memory cap (SIGKILL) or crashed: record it and go on with the rest
            raise Crashed("memout" if res.returncode in (-9, 137) else "error",
                          f"exit {res.returncode}: {res.stderr[-200:].strip()}")
        state, sub, unsat, unknown = parse(res.stdout)
        detail = f"classes={len(t['classify'])} axioms={len(t['premises'])}"
        if not ref_path.exists():
            status = "noref"
        else:
            rstate, rsub, runsat, _ = parse(ref_path.read_text())
            if state != rstate:
                status, detail = "wrong", detail + f" dali={state} reference={rstate}"
            elif state == "inconsistent":
                status = "pass"
            else:
                undecided = lambda p: p[0] in unknown or p[1] in unknown
                extra = {p for p in sub - rsub}
                missing = {p for p in rsub - sub if not undecided(p)}
                xu, mu = unsat - runsat, {a for a in runsat - unsat if a not in unknown}
                if extra or missing or xu or mu:
                    status = "wrong"
                    detail += f" extra={len(extra)} missing={len(missing)} extra_unsat={len(xu)} missing_unsat={len(mu)}"
                    sample = sorted(extra)[:1] + sorted(missing)[:1]
                    detail += " e.g. " + " ".join("<".join(p) for p in sample)
                elif unknown:
                    status, detail = "partial", detail + f" unknown={len(unknown)}"
                else:
                    status = "pass"
    except Unsupported as e:
        status, detail = "unsupported", str(e)
    except subprocess.TimeoutExpired:
        status = "timeout"
    except Crashed as e:
        status, detail = e.args
    except RecursionError:
        status, detail = "unsupported", "nesting too deep for the reader"
    ms = round(1000 * (time.monotonic() - start))
    return status, f"{name}\t{status}\tms={ms}\t{detail}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["reference", "run"])
    ap.add_argument("--track", default="el/classification", help="pool_sample/<profile>/<task>")
    ap.add_argument("--reasoner", default="hermit", choices=["hermit", "elk"])
    ap.add_argument("--reference", default="hermit", choices=["hermit", "elk"])
    ap.add_argument("--out", default="data/ore2015/results")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--memory", default="12G")
    ap.add_argument("--heap", default="8g")
    ap.add_argument("--limit", type=int, default=0, help="only the first N ontologies")
    ap.add_argument("--max-axioms", type=int, default=0, help="skip larger ontologies (by the ORE metadata)")
    ap.add_argument("--rerun", action="store_true", help="reference: run again even if a result exists (to time it)")
    ap.add_argument("--tag", default="", help="suffix for the log file names")
    args = ap.parse_args()
    names = [l.strip() for l in (ROOT / args.track / "fileorder.txt").read_text().splitlines() if l.strip()]
    if args.max_axioms:
        import csv
        size = {r["ore2015_filename"].strip(): int(r["logical_axiom_count"] or 0)
                for r in csv.DictReader((ROOT / args.track / "metadata.csv").open())}
        names = [n for n in names if size.get(n, 0) <= args.max_axioms]
    if args.limit:
        names = names[:args.limit]
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.mode == "reference":
            # Wall time of one JVM per ontology: start-up, parsing and classification
            log = Path(args.out) / f"{args.reasoner}-{args.track.replace('/', '-')}{args.tag}.tsv"
            log.parent.mkdir(parents=True, exist_ok=True)
            with log.open("w") as f:
                for name, what in pool.map(lambda n: reference(args, n), names):
                    print(f"{name}\t{what}", file=f, flush=True)
                    print(name, what, flush=True)
            return
        counts = Counter()
        log = Path(args.out) / f"dali-{args.track.replace('/', '-')}{args.tag}.tsv"
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("w") as f:
            for status, line in pool.map(lambda n: run(args, n), names):
                counts[status] += 1
                print(line, file=f, flush=True)
                print(line, flush=True)
    print(f"ORE {args.track} vs {args.reference}: {len(names)} ontologies", dict(counts))


if __name__ == "__main__":
    main()

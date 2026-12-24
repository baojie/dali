"""Check modularity entailments and inspect every misc ontology for consistency."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time

import functional
import owl
import syntax
from rdfxml import OWL, Unsupported, read, write
from stage3 import closure

# Consistency of the original, unmodified files as asserted in Pellet's
# JenaTests and BlockingTests. Other misc files have no shared manifest.
EXPECTED = {
    "3Sat.owl": "true",
    "infiniteChain.owl": "false",
    "ticket-96-test-case.rdf": "true",
    "one+one-inconsistent.owl": "false",
    "one+one-consistent-but-all-unsat.owl": "true",
    "one+one-consistent-and-all-inf-sat.owl": "true",
}


def load(path, files):
    """The triples of an RDF document and its imports, or the functional-syntax text of an
    OWL/XML, Manchester or functional-syntax document."""
    if path.suffix not in (".owl", ".rdf", ".ttl", ".nt", ".ofn", ".owx", ".omn"):
        raise Unsupported("input format " + path.suffix)
    uri = path.resolve().as_uri()
    kind = syntax.sniff(path.read_bytes())
    if kind not in syntax.TRIPLES:
        parsed = functional.merge([syntax.tree(path.read_bytes(), uri, kind)], lambda b: (
            syntax.tree(files[b].read_bytes(), b) if b in files else (_ for _ in ()).throw(
                Unsupported("unresolved document " + b))))
        return functional.write(parsed)
    graph = closure([uri], files)
    reserved = {OWL + r for r in ("topDataProperty",)}
    for triple in graph:
        for term in triple:
            if term in reserved:
                raise Unsupported("built-in property " + term)
    if graph != read(write(graph), uri):
        raise RuntimeError("round-trip failure " + path.name)
    return graph


def run(path, files, seconds):
    modular = path.parent.name == "modularity"
    expected = "true" if modular else EXPECTED.get(path.name, "n/a")
    start = time.monotonic()
    certificate, detail = "none", ""
    try:
        premises = load(path, files)
        conclusions = load(path.with_name(path.stem + "-conclusions.owl"), files) if modular else None
        if isinstance(premises, str) or isinstance(conclusions, str):
            if not all(x is None or isinstance(x, str) for x in (premises, conclusions)):
                raise Unsupported("premises and conclusions in different kinds of syntax")
            task = functional.problem(premises, conclusions)
        else:
            task = owl.problem(premises, conclusions, headers="ignore")
        if modular and not task["conclusions"]:
            raise RuntimeError("empty conclusion " + path.name)
        detail = f"axioms={len(task['premises'])} goals={len(task['conclusions'] or [])}"
        result = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                                capture_output=True, text=True, timeout=seconds, check=True)
        answer, certificate, *why = result.stdout.strip().split("\t")
        detail += " " + " ".join(why)
        valid = ({"true": "proof", "false": "countermodel"} if modular else
                 {"true": "model", "false": "proof"})
        valid["unknown"] = "none"
        if valid.get(answer) != certificate:
            raise RuntimeError("invalid answer " + result.stdout)
    except Unsupported as e:
        answer, detail = "unsupported", str(e)
    except subprocess.TimeoutExpired:
        answer = "timeout"
    elapsed = round((time.monotonic() - start) * 1000)
    status = answer
    if answer in ("true", "false"):
        if expected == "n/a":
            status = "consistent" if answer == "true" else "inconsistent"
        else:
            status = "pass" if answer == expected else "wrong"
    line = (f"{path.parent.name}/{path.name}\texpected={expected}\tanswer={answer}\tms={elapsed}"
            f"\tcertificate={certificate}\t{status}\t{detail}")
    return status, line.rstrip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path("data/pellet"))
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 7))
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("timeout must be positive")
    output = Path("data/stage4-results")
    output.mkdir(exist_ok=True, parents=True)
    failed = False
    for suite, count in (("modularity", 9), ("misc", 75)):
        paths = sorted(p for p in (args.data / suite).iterdir() if p.is_file())
        files = {p.resolve().as_uri(): p for p in paths}
        inputs = [p for p in paths if not p.name.endswith("-conclusions.owl")]
        if len(inputs) != count:
            raise RuntimeError(f"expected {count} inputs in {suite}, got {len(inputs)}")
        if suite == "modularity":
            for p in inputs:
                if not p.with_name(p.stem + "-conclusions.owl").is_file():
                    raise RuntimeError("missing conclusions for " + p.name)
        counts = Counter(dict.fromkeys(("pass", "wrong", "unknown", "timeout", "unsupported"), 0))
        with (output / (suite + ".tsv")).open("w") as log, ThreadPoolExecutor(args.jobs) as pool:
            for status, line in pool.map(lambda p: run(p, files, args.timeout), inputs):
                counts[status] += 1
                print(line, file=log, flush=True)
                print(line, flush=True)
        print(suite + " summary: " + ", ".join(f"{k}={v}" for k, v in counts.items()), flush=True)
        failed |= counts["wrong"] > 0
    return failed


if __name__ == "__main__":
    raise SystemExit(main())

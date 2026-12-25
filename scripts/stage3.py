#!/usr/bin/env python3
"""Run manifest-defined OWL reasoning tests against the Lean checker."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from typing import NamedTuple
import subprocess
import sys
import time
import xml.etree.ElementTree as ET

import owl
import rdfxml
import syntax
from rdfxml import RDF, OWL, XML, Unsupported, q, resolve

OT = "http://www.w3.org/2002/03owlt/testOntology#"
RT = "http://www.w3.org/2000/10/rdf-tests/rdfcore/testSchema#"
WEB = "http://www.w3.org/2002/03owlt/"
LIEBIG = "http://www.informatik.uni-ulm.de/ki/Liebig/reasoner-eval/"
EXPECTED = {"ConsistencyTest": "true", "InconsistencyTest": "false",
            "PositiveEntailmentTest": "true", "NegativeEntailmentTest": "false",
            "ImportEntailmentTest": "true"}
# Tests whose expected entailment does not hold (tests/known-errata.md). The premises must still have a
# checked model in which this role is empty; otherwise the result counts as it is.
ERRATA = {"miscellaneous/Manifest010": WEB + "miscellaneous/consistent002#hasDrink",
          "description-logic/Manifest909": WEB + "description-logic/inconsistent909#f-K-to-1"}


class Case(NamedTuple):
    name: str
    kind: str
    levels: list
    docs: dict
    datatype: bool


def inventory(root):
    base = LIEBIG if root.name == "liebig-tests" else WEB
    files = {}
    for path in root.rglob("*"):
        if path.suffix in (".rdf", ".owl"):
            url = base + path.relative_to(root).as_posix()
            files[url] = path
            if path.suffix == ".rdf":
                files[url[:-4]] = path
    return files


def manifests(root):
    paths = sorted(root.rglob("Manifest*.rdf"))
    if not paths:
        raise RuntimeError("empty suite " + str(root))
    for path in paths:
        doc = ET.parse(path).getroot()
        [test] = list(doc)
        base = doc.attrib[q(XML, "base")]
        kind = rdfxml.iri(test.tag).removeprefix(OT)
        levels = [e.attrib[q(RDF, "resource")].removeprefix(OT)
                  for e in test.findall(q(OT, "level"))]
        docs = {}
        for key in ("inputDocument", "premiseDocument", "conclusionDocument"):
            docs[key] = [resolve(base, e.attrib[q(RDF, "about")])
                         for e in test.findall(q(RT, key) + "/" + q(RT, "RDF-XML-Document"))]
        if root.name == "owl-test" and not levels:
            raise RuntimeError("missing level in " + str(path))
        yield Case(str(path.relative_to(root).with_suffix("")), kind, levels, docs,
                   any(e.tag == q(OT, "notSupportedDatatype") for e in test))


def closure(urls, files):
    """Resolve imports offline. Scope blank nodes to a single source document."""
    todo = list(urls)
    visited = set()
    triples = []
    while todo:
        url = todo.pop()
        if url in visited:
            continue
        visited.add(url)
        if url not in files:
            raise Unsupported("unresolved document " + url)
        graph = syntax.triples(files[url].read_bytes(), url)

        def scope(t):
            if isinstance(t, str) and t.startswith("_:"):
                return "_:d" + str(len(visited)) + "_" + t[2:]
            return t

        for s, p, o in graph:
            if p == OWL + "imports":
                todo.append(o)
            else:
                triples.append((scope(s), p, scope(o)))
    return list(dict.fromkeys(triples))


def prepare(case, files):
    name, kind, levels, docs, dt = case
    if levels and not {"DL", "Lite"}.intersection(levels):
        raise Unsupported("OWL Full")
    if kind not in EXPECTED:
        raise Unsupported(kind)
    if dt:
        # The test assumes a reasoner that treats this datatype as unknown.
        raise Unsupported("test needs an unsupported datatype")
    entail = "Entailment" in kind
    inputs = docs["premiseDocument" if entail else "inputDocument"]
    outputs = docs["conclusionDocument"]
    if not inputs or (entail and not outputs):
        raise RuntimeError("missing document in " + name)
    for url in inputs + outputs:
        if url not in files:
            raise RuntimeError("missing manifest document " + url)
    premises = closure(inputs, files)
    goals = closure(outputs, files) if entail else None
    task = owl.problem(premises, goals)

    def reread(graph):
        if graph is None:
            return None
        again = rdfxml.read(rdfxml.write(graph), WEB)
        if graph != again:
            raise RuntimeError("triple round trip failed for " + name)
        return again

    if task != owl.problem(reread(premises), reread(goals)):
        raise RuntimeError("KB round trip failed for " + name)
    return task


def without(task, role):
    """The consistency of the premises together with: no element has a successor by this role."""
    return {"premises": task["premises"] + [["sub", ["ex", role, ["top"]], ["bot"]]], "conclusions": None}


def confirmed(task, role, timeout):
    try:
        result = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(without(task, role)) + "\n",
                                text=True, capture_output=True, timeout=timeout, check=True)
    except subprocess.TimeoutExpired:
        return False
    return result.stdout.strip().split("\t")[:2] == ["true", "model"]


def run(case, files, timeout):
    start = time.monotonic()
    name, kind, levels = case.name, case.kind, case.levels
    expected = EXPECTED.get(kind, "n/a")
    cert, reason = "none", ""
    try:
        task = prepare(case, files)
        result = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                                text=True, capture_output=True, timeout=timeout)
        if result.returncode:
            raise RuntimeError(f"{name} exit {result.returncode}: {result.stderr}")
        answer, cert, *detail = result.stdout.strip().split("\t")
        reason = " ".join(detail)
        certificates = ({"true": "model", "false": "proof"} if task["conclusions"] is None
                        else {"true": "proof", "false": "countermodel"})
        certificates["unknown"] = "none"
        if certificates.get(answer) != cert:
            raise RuntimeError(f"{name} invalid output: {result.stdout}")
    except subprocess.TimeoutExpired:
        answer = "timeout"
    except Unsupported as e:
        answer, reason = "unsupported", str(e)
    elapsed = round((time.monotonic() - start) * 1000)
    status = answer if answer not in ("true", "false") else "pass" if expected == answer else "wrong"
    if status in ("wrong", "timeout") and name in ERRATA and confirmed(task, ERRATA[name], timeout):
        status, reason = "erratum", "the premises have a checked model without " + ERRATA[name]
    return status, (f"{name}\t{kind}\tlevel={','.join(levels)}\texpected={expected}\tanswer={answer}"
                    f"\tms={elapsed}\tcertificate={cert}\t{status}\t{reason}")


def groups(root, cases):
    if root.name == "liebig-tests":
        yield root.name, cases
        return
    yield "owl-test", [c for c in cases if c.kind in EXPECTED and c.kind != "ImportEntailmentTest"]
    yield "owl-test-import", [c for c in cases if c.kind == "ImportEntailmentTest"]
    yield "owl-test-other", [c for c in cases if c.kind not in EXPECTED]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=Path("data/pellet"))
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--jobs", type=int, default=4, choices=range(1, 7))
    args = ap.parse_args()
    if args.timeout <= 0:
        ap.error("timeout must be positive")
    output = Path("data/stage3-results")
    output.mkdir(parents=True, exist_ok=True)
    failed = False
    for suite in ("liebig-tests", "owl-test"):
        root = args.data / suite
        files = inventory(root)
        cases = list(manifests(root))
        expected_count = 31 if suite == "liebig-tests" else 306
        if len(cases) != expected_count:
            raise RuntimeError(f"{suite}: expected {expected_count} manifests, found {len(cases)}")
        if suite == "liebig-tests":
            used = {files[u] for case in cases for urls in case.docs.values() for u in urls}
            print("Unreferenced OWL files:", ", ".join(sorted(
                f.name for f in root.glob("*.owl") if f not in used)), flush=True)
        for label, group in groups(root, cases):
            counts = Counter(dict.fromkeys(["pass", "wrong", "unknown", "timeout", "unsupported", "erratum"], 0))
            with (output / (label + ".tsv")).open("w") as log, ThreadPoolExecutor(args.jobs) as pool:
                for status, line in pool.map(lambda c: run(c, files, args.timeout), group):
                    counts[status] += 1
                    print(label + "/" + line, flush=True)
                    print(line, file=log, flush=True)
            print(label + " summary: " + ", ".join(f"{k}={v}" for k, v in counts.items()), flush=True)
            failed |= counts["wrong"] > 0
    return failed


if __name__ == "__main__":
    sys.exit(main())

"""Run the frozen W3C OWL 2 DL Direct Semantics reasoning tasks."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import time
import xml.etree.ElementTree as ET

import functional
import owl
from rdfxml import RDF, OWL, TYPE, Unsupported, q, read, write

TEST = "http://www.w3.org/2007/OWL/testOntology#"
EXPECTED = {"ConsistencyTest": "true", "InconsistencyTest": "false",
            "PositiveEntailmentTest": "true", "NegativeEntailmentTest": "false"}
GOALS = {"PositiveEntailmentTest": "ConclusionOntology",
         "NegativeEntailmentTest": "NonConclusionOntology"}
SPECIAL = {"propertyChainAxiom", "hasKey", "hasSelf", "IrreflexiveProperty",
           "ReflexiveProperty", "AsymmetricProperty", "propertyDisjointWith",
           "AllDisjointProperties", "NegativePropertyAssertion", "disjointUnionOf",
           "AllDisjointClasses", "minQualifiedCardinality", "maxQualifiedCardinality",
           "qualifiedCardinality", "topObjectProperty", "bottomObjectProperty",
           "topDataProperty", "bottomDataProperty", "DatatypeProperty"}


def refs(node, field):
    return [x.attrib[q(RDF, "resource")] for x in node.findall(field)]


def tags(node, field):
    return [v.split("#")[-1] for v in refs(node, field)]


def tasks(root):
    cases = root.findall(q(TEST, "TestCase"))
    if len(cases) != 489:
        raise ValueError("unexpected OWL 2 corpus size")
    index = {e.get(q(RDF, "about")): e for e in root if e.find(q(TEST, "importedOntologyIRI")) is not None}
    for t in cases:
        if "DL" not in tags(t, q(TEST, "species")) or "DIRECT" not in tags(t, q(TEST, "semantics")):
            continue
        imports = {}
        for link in refs(t, q(TEST, "importedOntology")):
            e = index[link]
            iri, = refs(e, q(TEST, "importedOntologyIRI"))
            imports[iri] = e.findtext(q(TEST, "rdfXmlInputOntology"))
        group, = tags(t, q(TEST, "status")) or ["Unclassified"]
        for kind in tags(t, q(RDF, "type")):
            if kind in EXPECTED:
                yield group, t, kind, imports


def graph(text, base, imports):
    seen, out = set(), []

    def visit(src, iri):
        if iri in seen:
            return
        seen.add(iri)
        prefix = "_:d" + str(len(seen)) + "_"

        def local(x):
            return prefix + x[2:] if owl.blank(x) else x

        triples = read(src.encode(), iri)
        if triples != read(write(triples), iri):
            raise RuntimeError("RDF round-trip failure " + iri)
        for s, p, o in triples:
            if p == OWL + "imports":
                if o not in imports:
                    raise Unsupported("unresolved import " + str(o))
                visit(imports[o], o)
            elif (p, o) != (TYPE, OWL + "Ontology") and p not in owl.METADATA:
                out.append((local(s), p, local(o)))

    visit(text, base)
    return list(dict.fromkeys(out))


def problem(t, kind, imports):
    iri = t.attrib[q(RDF, "about")]

    def document(field):
        text = t.findtext(q(TEST, "rdfXml" + field))
        if text is None:
            if t.find(q(TEST, "fs" + field)) is not None:
                raise Unsupported("functional syntax only")
            raise Unsupported("missing " + field)
        return graph(text, iri + "/" + field, imports)

    kb = document("PremiseOntology")
    goal = document(GOALS[kind]) if kind in GOALS else None
    terms = {x for triple in kb + (goal or []) for x in triple}
    missing = sorted(p for p in SPECIAL if OWL + p in terms)
    if missing:
        raise Unsupported(",".join(missing))
    return owl.problem(kb, goal)


def functional_problem(t, kind):
    premise = t.findtext(q(TEST, "fsPremiseOntology"))
    goal = t.findtext(q(TEST, "fs" + GOALS[kind])) if kind in GOALS else None
    if premise is None or (kind in GOALS and goal is None):
        raise Unsupported("missing functional syntax")
    return functional.problem(premise, goal)


def solve(item, args, syntax):
    group, t, kind, imports = item
    name = t.findtext(q(TEST, "identifier"))
    start = time.monotonic()
    expected, cert, detail = EXPECTED[kind], "none", ""
    try:
        obj = problem(t, kind, imports) if syntax == "rdf" else functional_problem(t, kind)
        result = subprocess.run([args.binary], input=json.dumps(obj) + "\n",
                                capture_output=True, text=True, timeout=args.timeout, check=True)
        answer, cert, *why = result.stdout.strip().split("\t")
        detail = " ".join(why)
        valid = ({"true": "proof", "false": "countermodel"} if kind in GOALS else
                 {"true": "model", "false": "proof"})
        valid["unknown"] = "none"
        if valid.get(answer) != cert:
            raise RuntimeError("invalid answer " + result.stdout)
        status = "unknown" if answer == "unknown" else ("pass" if expected == answer else "wrong")
    except Unsupported as error:
        status, detail = "unsupported", str(error)
        answer = status
    except subprocess.TimeoutExpired:
        status = answer = "timeout"
    elapsed = round(1000 * (time.monotonic() - start))
    line = f"{group}\t{name}\t{kind}\t{expected}\t{answer}\t{cert}\t{elapsed}\t{status}\t{detail}"
    return group, status, detail, line + "\t" + syntax


def run(item, args):
    _, t, kind, _ = item
    rdf = solve(item, args, "rdf")
    if t.find(q(TEST, "fsPremiseOntology")) is None:
        return rdf, None
    fs = solve(item, args, "fs")
    if rdf[1] == "unsupported":
        if fs[1] != "unsupported" or rdf[2] == "functional syntax only":
            return fs, rdf
    return rdf, fs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--jobs", type=int, default=4, choices=range(1, 7))
    parser.add_argument("--binary", default=".lake/build/bin/daliowl")
    parser.add_argument("--out", type=Path, default=Path("data/owl2/results.tsv"))
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("timeout must be positive")
    jobs = list(tasks(ET.parse("data/owl2/all.rdf").getroot()))
    counts = Counter(k for group, _, k, _ in jobs if group == "Approved")
    if counts != dict(zip(EXPECTED, [169, 97, 75, 9])) or sum(g == "Extracredit" for g, *_ in jobs) != 31:
        raise ValueError("unexpected OWL 2 task counts")
    groups, features = {}, Counter()
    with (args.out.open("w") as log, args.out.with_suffix(".alternate.tsv").open("w") as alt,
          ThreadPoolExecutor(args.jobs) as pool):
        checked = conflicts = 0
        for (group, status, detail, line), other in pool.map(lambda j: run(j, args), jobs):
            if other:
                print(other[3], file=alt)
                if other[1] == "wrong":
                    print(other[3])
                    conflicts += 1
                if status == other[1] == "pass":
                    checked += 1
            print(line, file=log, flush=True)
            groups.setdefault(group, Counter())[status] += 1
            if status == "wrong":
                print(line, flush=True)
            if status == "unsupported" and group in ("Approved", "Extracredit"):
                features[detail] += 1
    for group, cnt in groups.items():
        print(group, sum(cnt.values()), dict(cnt))
    print("Unsupported in Approved and Extracredit", features.most_common())
    print("Both readers passed", checked)
    return conflicts > 0 or any(cnt["wrong"] for cnt in groups.values())


if __name__ == "__main__":
    raise SystemExit(main())

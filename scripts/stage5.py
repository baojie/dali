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
import manchester
import owl
import owlxml
import turtle
from rdfxml import RDF, OWL, TYPE, Unsupported, q, read, write

TEST = "http://www.w3.org/2007/OWL/testOntology#"
EXPECTED = {"ConsistencyTest": "true", "InconsistencyTest": "false",
            "PositiveEntailmentTest": "true", "NegativeEntailmentTest": "false"}
GOALS = {"PositiveEntailmentTest": "ConclusionOntology",
         "NegativeEntailmentTest": "NonConclusionOntology"}
SPECIAL = {"topDataProperty"}


def refs(node, field):
    return [x.attrib[q(RDF, "resource")] for x in node.findall(field)]


def tags(node, field):
    return [v.split("#")[-1] for v in refs(node, field)]


def tasks(root):
    cases = root.findall(q(TEST, "TestCase"))
    if len(cases) != 489:
        raise ValueError("unexpected OWL 2 corpus size")
    index = {e.get(q(RDF, "about")): e for e in root if e.find(q(TEST, "importedOntologyIRI")) is not None}
    # Imported documents can import others, which only their own test cases mention.
    shared = {refs(e, q(TEST, "importedOntologyIRI"))[0]: e.findtext(q(TEST, "rdfXmlInputOntology"))
              for e in index.values()}
    for t in cases:
        if "DL" not in tags(t, q(TEST, "species")) or "DIRECT" not in tags(t, q(TEST, "semantics")):
            continue
        imports = shared.copy()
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
    return owl.problem(kb, goal, owl2=True)


def functional_problem(t, kind):
    premise = t.findtext(q(TEST, "fsPremiseOntology"))
    goal = t.findtext(q(TEST, "fs" + GOALS[kind])) if kind in GOALS else None
    if premise is None or (kind in GOALS and goal is None):
        raise Unsupported("missing functional syntax")
    return functional.problem(premise, goal)


FIELDS = ("PremiseOntology", "ConclusionOntology", "NonConclusionOntology")


def export(jobs, root):
    """Write each RDF/XML document of the tasks to ROOT, with a list for scripts/Convert.java."""
    lines, done = [], set()
    for _, t, _, imports in jobs:
        iri = t.attrib[q(RDF, "about")]
        docs = [(iri + "/" + f, t.findtext(q(TEST, "rdfXml" + f)) or t.findtext(q(TEST, "fs" + f)))
                for f in FIELDS]
        for base, text in docs + list(imports.items()):
            if text is None or base in done:
                continue
            done.add(base)
            # Functional syntax only where a test has no RDF/XML
            path = root / (str(len(done)) + (".owl" if text.lstrip().startswith("<") else ".fss"))
            path.write_text(text)
            lines.append(f"{path}\t{base}")
    (root / "list.tsv").write_text("\n".join(lines) + "\n")


DOCS = Path("data/owl2/docs")
READERS = {"owx": owlxml.read, "omn": manchester.read, "ofn": lambda b: functional.parse(b.decode())}
WRITERS = {"owx": owlxml.write, "omn": manchester.write}
_converted = {}


def converted(base, ext):
    """The OWL API's rendering of a document in another syntax (scripts/syntaxes.sh)."""
    if not _converted:
        for line in (DOCS / "list.tsv").read_text().splitlines():
            path, iri = line.split("\t")
            _converted[iri] = Path(path)
    if base not in _converted:
        raise Unsupported("unresolved import " + base)
    path = _converted[base]
    error = path.with_suffix(".error")
    if error.exists():
        raise Unsupported("OWL API cannot read it: " + error.read_text().strip()[:60])
    return path.with_suffix("." + ext).read_bytes()


def converted_problem(t, kind, syntax):
    iri = t.attrib[q(RDF, "about")]
    fields = ["PremiseOntology"] + ([GOALS[kind]] if kind in GOALS else [])
    for f in fields:
        if t.findtext(q(TEST, "rdfXml" + f)) is None and t.findtext(q(TEST, "fs" + f)) is None:
            raise Unsupported("missing " + f)
    if syntax == "ttl":
        def graph_ttl(base):
            seen, out = set(), []

            def visit(b):
                if b in seen:
                    return
                seen.add(b)
                prefix = "_:d" + str(len(seen)) + "_"
                triples = turtle.read(converted(b, "ttl"), b)
                if triples != turtle.read(turtle.write(triples), b):
                    raise RuntimeError("Turtle round-trip failure " + b)
                for s_, p_, o_ in triples:
                    local = lambda x: prefix + x[2:] if owl.blank(x) else x
                    if p_ == OWL + "imports":
                        visit(o_)
                    elif (p_, o_) != (TYPE, OWL + "Ontology") and p_ not in owl.METADATA:
                        out.append((local(s_), p_, local(o_)))
            visit(base)
            return list(dict.fromkeys(out))
        docs = [graph_ttl(iri + "/" + f) for f in fields]
        terms = {x for triple in sum(docs, []) for x in triple}
        missing = sorted(p for p in SPECIAL if OWL + p in terms)
        if missing:
            raise Unsupported(",".join(missing))
        return owl.problem(docs[0], docs[1] if len(docs) > 1 else None, owl2=True)
    reader = READERS[syntax]
    texts = []
    for f in fields:
        merged = functional.merge([reader(converted(iri + "/" + f, syntax))],
                                  lambda b: reader(converted(b, syntax)))
        texts.append(functional.write(merged))
    return functional.problem(texts[0], texts[1] if len(texts) > 1 else None)


def rewritten_problem(t, kind, syntax):
    """The W3C functional-syntax documents, written by our own printer in SYNTAX and read back."""
    fields = ["PremiseOntology"] + ([GOALS[kind]] if kind in GOALS else [])
    texts = []
    for f in fields:
        src = t.findtext(q(TEST, "fs" + f))
        if src is None:
            raise Unsupported("missing functional syntax")
        parsed = functional.parse(src)
        again = READERS[syntax](WRITERS[syntax](parsed).encode())
        texts.append(functional.write(functional.merge([again], lambda b: (_ for _ in ()).throw(
            Unsupported("unresolved import " + b)))))
    return functional.problem(texts[0], texts[1] if len(texts) > 1 else None)


# Tests whose expected answer is wrong (tests/known-errata.md): the premises have a checked model
# in which this role is empty
ERRATA = {"WebOnt-description-logic-909": "http://www.w3.org/2002/03owlt/description-logic/inconsistent909#f-K-to-1"}


def erratum(obj, role, args):
    empty = dict(obj, premises=obj["premises"] + [["sub", ["top"], ["all", role, ["bot"]]]])
    try:
        out = subprocess.run([args.binary], input=json.dumps(empty) + "\n", capture_output=True,
                             text=True, timeout=args.timeout, check=True).stdout
    except subprocess.TimeoutExpired:
        return False
    return out.strip().split("\t")[:2] == ["true", "model"]


def solve(item, args, syntax):
    group, t, kind, imports = item
    name = t.findtext(q(TEST, "identifier"))
    start = time.monotonic()
    expected, cert, detail = EXPECTED[kind], "none", ""
    try:
        if syntax == "rdf":
            obj = problem(t, kind, imports)
        elif syntax == "fs":
            obj = functional_problem(t, kind)
        elif syntax.startswith("fs-"):
            obj = rewritten_problem(t, kind, syntax[3:])
        else:
            obj = converted_problem(t, kind, syntax)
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
        if status == "wrong" and name in ERRATA and obj["conclusions"] is None and erratum(obj, ERRATA[name], args):
            status, detail = "erratum", "the premises have a checked model without " + ERRATA[name]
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
    if args.syntax != "rdf":
        return solve(item, args, args.syntax), None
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
    parser.add_argument("--export", type=Path, help="write the RDF/XML documents here and stop")
    parser.add_argument("--syntax", default="rdf", choices=["rdf", "fs", "ttl", "owx", "omn", "ofn",
                                                            "fs-owx", "fs-omn"],
                        help="rdf: RDF/XML, checked against the W3C functional syntax where given; "
                             "fs: the W3C functional syntax; ttl, owx, omn, ofn: the OWL API's "
                             "rendering in Turtle, OWL/XML, Manchester or functional syntax; fs-owx, "
                             "fs-omn: the W3C functional syntax through our OWL/XML or Manchester printer")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("timeout must be positive")
    jobs = list(tasks(ET.parse("data/owl2/all.rdf").getroot()))
    counts = Counter(k for group, _, k, _ in jobs if group == "Approved")
    if counts != dict(zip(EXPECTED, [169, 97, 75, 9])) or sum(g == "Extracredit" for g, *_ in jobs) != 31:
        raise ValueError("unexpected OWL 2 task counts")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        return export(jobs, args.export)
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

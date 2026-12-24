"""Run the W3C RDF 1.1 Turtle and N-Triples tests (scripts/fetch-rdf-tests.sh) on scripts/turtle.py."""
from collections import Counter
from pathlib import Path
import sys

import turtle
from rdfxml import RDF, Literal, Unsupported

MF = "http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#"
RDFT = "http://www.w3.org/ns/rdftest#"


def isomorphic(g, h):
    """Equal up to a renaming of blank nodes; backtracking is enough for test-sized graphs."""
    g, h = set(g), set(h)
    if len(g) != len(h):
        return False

    def blanks(graph):
        return sorted({x for t in graph for x in (t[0], t[2]) if isinstance(x, str) and x.startswith("_:")})

    bg, bh = blanks(g), blanks(h)
    if len(bg) != len(bh):
        return False

    def sig(graph, b):
        return sorted((p, "s" if s == b else "o", "" if (s if s != b else o).startswith("_:") else str(s if s != b else o))
                      for s, p, o in graph if b in (s, o) and not isinstance(s if s != b else o, Literal)
                      ) + sorted((p, repr(o)) for s, p, o in graph if s == b and isinstance(o, Literal))

    sh = {b: sig(h, b) for b in bh}
    candidates = {b: [c for c in bh if sh[c] == sig(g, b)] for b in bg}

    def search(i, mapping, used):
        if i == len(bg):
            m = lambda x: mapping.get(x, x) if isinstance(x, str) else x
            return {(m(s), p, m(o)) for s, p, o in g} == h
        for c in candidates[bg[i]]:
            if c not in used:
                mapping[bg[i]] = c
                if search(i + 1, mapping, used | {c}):
                    return True
        mapping.pop(bg[i], None)
        return False

    return search(0, {}, frozenset())


def main(root=Path("data/rdf-tests")):
    counts, failures = Counter(), []
    for suite in ("rdf-turtle", "rdf-n-triples"):
        folder = root / suite
        base = "https://w3c.github.io/rdf-tests/rdf/rdf11/" + suite + "/"
        manifest = turtle.read((folder / "manifest.ttl").read_bytes(), base + "manifest.ttl")
        index = {}
        for s, p, o in manifest:
            index.setdefault(s, {})[p] = o
        head = next(o for s, p, o in manifest if p == MF + "entries")
        while head != RDF + "nil":
            test = index[head][RDF + "first"]
            head = index[head][RDF + "rest"]
            kind = index[test][RDF + "type"].removeprefix(RDFT)
            action = index[test][MF + "action"]
            name = action.removeprefix(base)
            text = (folder / name).read_bytes()
            try:
                graph = turtle.read(text, action, ntriples=suite == "rdf-n-triples")
                outcome = "parsed"
            except (Unsupported, UnicodeDecodeError, KeyError, ValueError) as error:
                graph, outcome = None, "rejected: " + str(error)[:60]
            if kind.endswith("NegativeSyntax") or kind.endswith("NegativeEval"):
                ok = graph is None
            elif kind.endswith("PositiveSyntax"):
                ok = graph is not None
            else:
                result = index[test][MF + "result"]
                expected = turtle.read((folder / result.removeprefix(base)).read_bytes(), result)
                ok = graph is not None and isomorphic(graph, expected)
            counts[(suite, kind, ok)] += 1
            if not ok:
                failures.append(f"{suite}\t{kind}\t{name}\t{outcome}")
    for line in failures:
        print(line)
    for (suite, kind, ok), n in sorted(counts.items()):
        print(suite, kind, "pass" if ok else "fail", n)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())

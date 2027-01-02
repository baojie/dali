"""Map OWL RDF graphs to the normalized Lean input."""
from collections import Counter, defaultdict
from itertools import combinations
import hashlib
import json
import datatypes
from rdfxml import RDF, RDFS, OWL, TYPE, XSD, Literal, Unsupported

TOP = ["top"]
BOT = ["bot"]
BOOL = {OWL + x for x in ("intersectionOf", "unionOf", "complementOf", "oneOf")}
FACETS = {OWL + x for x in ("someValuesFrom", "allValuesFrom", "hasValue",
                            "minCardinality", "maxCardinality", "cardinality", "hasSelf",
                            "minQualifiedCardinality", "maxQualifiedCardinality",
                            "qualifiedCardinality")}
STRUCT = {RDF + "first", RDF + "rest", OWL + "onProperty", OWL + "onClass",
          OWL + "distinctMembers", OWL + "members", OWL + "sourceIndividual",
          OWL + "assertionProperty", OWL + "targetIndividual",
          OWL + "targetValue", OWL + "onDataRange", OWL + "onDatatype", OWL + "withRestrictions",
          OWL + "datatypeComplementOf"} | {XSD + f for f in datatypes.FACETS + ("pattern",)}
REIFIED = [OWL + x for x in ("annotatedSource", "annotatedProperty", "annotatedTarget")]
UNIVERSAL, EMPTY = OWL + "topObjectProperty", OWL + "bottomObjectProperty"
EMPTY_DATA = OWL + "bottomDataProperty"
TOP_DATA = OWL + "topDataProperty"
METADATA = {RDFS + x for x in ("comment", "label", "seeAlso", "isDefinedBy")} | {
    OWL + x for x in ("versionInfo", "priorVersion", "backwardCompatibleWith", "incompatibleWith")}
DECL = {OWL + x for x in ("Ontology", "Class", "ObjectProperty", "Restriction",
                          "AnnotationProperty", "NamedIndividual", "DatatypeProperty",
                          "DataRange")} | {RDF + "List", RDFS + "Datatype"}


def blank(t):
    return isinstance(t, str) and t.startswith("_:")


def named(t):
    if isinstance(t, Literal):
        raise Unsupported("datatype literal")
    if blank(t):
        raise Unsupported("anonymous property")
    return t


def fold(op, cs):
    if not cs:
        return TOP if op == "and" else BOT
    acc = cs[-1]
    for c in reversed(cs[:-1]):
        acc = [op, c, acc]
    return acc


NAMED = ["atom", "named individual"]


def expand_keys(keys, axioms, inverses):
    """Axioms for HasKey, given as (class, properties, data properties).

    A key applies to named individuals that share named values or data values, so it is a
    finite set of concept inclusions, one per pair. NAMED needs only the inclusions that put
    names into it: a model may always shrink it to exactly those elements."""
    if not keys:
        return []
    found, todo = set(), list(axioms) + [k[0] for k in keys]
    while todo:
        x = todo.pop()
        if x[0] == "nom":
            found.add(x[1])
        elif x[0] not in ("data", "chain"):
            todo.extend(y for y in x[1:] if isinstance(y, list))
    names = sorted(a for a in found if not blank(a))
    out = [["sub", ["nom", a], NAMED] for a in names]
    for c, roles, data in keys:
        def inverse(r):
            if r.startswith("inverse "):
                return r.removeprefix("inverse ")
            inverses.add(r)
            return "inverse " + r

        for a, b in combinations(names, 2):
            other = ["and", ["nom", b], c]
            shared = [["ex", r, ["and", NAMED, ["ex", inverse(r), other]]] for r in roles]
            shared += [["ex", d, ["ex", inverse(d), other]] for d in data]
            out.append(["sub", fold("and", [["nom", a], c] + shared), ["nom", b]])
    return out


def used_data(data, axioms):
    if repr(TOP_DATA) in str(axioms):
        raise Unsupported("top data property")
    text = str(axioms)
    return {r for r in data if repr(r) in text}


def distinct(noms):
    """Axioms that make the nominals pairwise different (DifferentIndividuals, AllDifferent).

    For many members, n² pairs {a} ⊑ ¬{b} put n labels on every node of an individual. Instead,
    member i gets the binary digits of i on fresh names (bit j: {a} ⊑ B_j or {a} ⊑ ¬B_j), n log n
    axioms: two members with the same element would need a digit both ways. Any model of the
    rest with different members becomes a model of these by reading B_j as the members whose
    digit j is 1, so nothing about the other names is entailed or lost. The fresh names contain
    spaces, so they cannot be IRIs and are not classified."""
    if len(noms) < 16 or len({json.dumps(a) for a in noms}) < len(noms):
        return [(a, ["neg", b]) for a, b in combinations(noms, 2)]
    tag = hashlib.sha1(json.dumps(noms).encode()).hexdigest()[:12]
    bits = (len(noms) - 1).bit_length()
    return [(a, ["atom", f"distinct {tag} bit {j}"] if i >> j & 1 else ["neg", ["atom", f"distinct {tag} bit {j}"]])
            for i, a in enumerate(noms) for j in range(bits)]


def drop_top_data(axioms):
    """OWL 2 DL §11.2 allows the top data property only as the superproperty.
    Every data relation is included in the full object by data product, in
    premises and conclusions alike. Leave other uses for used_data to reject.
    """
    return [x for x in axioms if not (x[0] == "incl" and x[2] == TOP_DATA and x[1] != TOP_DATA)]


def drop_trivial_top(axioms):
    """Drop r ⊑ owl:topObjectProperty and chains into it: every model satisfies them once the top
    property is the universal relation. If nothing else mentions it, its definition (an anchor
    nominal that every element reaches) is then not added at all, which keeps a KB without nominals
    free of them. Any model of the rest becomes a model of the original by reading the top property
    as the universal relation, so nothing else is entailed or lost."""
    inv = {UNIVERSAL, "inverse " + UNIVERSAL}
    out = [x for x in axioms if not (x[0] in ("incl", "chain") and x[-1] in inv)]
    def mentions(x):
        return UNIVERSAL in json.dumps(x)
    if not any(mentions(x) for x in out if not (x[0] == "inv" and set(x[1:]) <= inv)):
        out = [x for x in out if not (x[0] == "inv" and set(x[1:]) <= inv)]
    return out


def builtins(axioms):
    """Define owl:topObjectProperty and owl:bottomObjectProperty where they are used.

    The top property is symmetric and transitive and relates everything to one anonymous
    element, so it relates every pair. The anchor's name contains spaces and cannot be an IRI."""
    names, todo = set(), list(axioms)
    while todo:
        x = todo.pop()
        if isinstance(x, list):
            todo.extend(x)
        elif isinstance(x, str):
            names.add(x.removeprefix("inverse "))
    out = []
    if UNIVERSAL in names:
        out += [["trans", UNIVERSAL], ["inv", UNIVERSAL, UNIVERSAL],
                ["sub", TOP, ["ex", UNIVERSAL, ["nom", "anchor of the top property"]]]]
    for r in sorted({EMPTY, EMPTY_DATA} & names):
        out.append(["sub", TOP, ["all", r, BOT]])
    return out


class Mapping:
    def __init__(self, graph, annotations, conclusion, owl2=False):
        self.conclusion = conclusion
        self.annotation_properties = METADATA | set(annotations)
        self.declarations = DECL | ({RDFS + "Class"} if owl2 else set())
        if owl2:
            # In OWL 2 annotations and axioms about annotation properties have no semantics.
            graph = [(s, p, o) for s, p, o in graph if not (
                p in METADATA or p in annotations or
                s in annotations and p in (RDFS + "domain", RDFS + "range", RDFS + "subPropertyOf"))]
        self.index = defaultdict(lambda: defaultdict(list))
        self.graph = []
        self.incoming = Counter()
        self.used = set()
        self.inverses = set()
        self.keys = []
        self.classes = {s for s, p, o in graph if p == TYPE and o == OWL + "Class"}
        self.roles = {s for s, p, o in graph if p == TYPE and o == OWL + "ObjectProperty"}
        self.datatypes = {s for s, p, o in graph if p == TYPE and o in (RDFS + "Datatype", OWL + "DataRange")}
        # An ontology header and what it says about the ontology have no meaning for entailment.
        headers = {s for s, p, o in graph if p == TYPE and o == OWL + "Ontology"}
        about = METADATA | set(annotations) | {OWL + x for x in (
            "imports", "versionIRI", "priorVersion", "backwardCompatibleWith", "incompatibleWith")}
        graph = [(s, p, o) for s, p, o in graph if not (
            s in headers and ((p == TYPE and o == OWL + "Ontology") or p in about))]
        for s, p, o in graph:
            if conclusion and p == TYPE and o == OWL + "Ontology":
                raise Unsupported("owl:Ontology in conclusion")
            if p in METADATA or p in annotations:
                if conclusion and not owl2:
                    raise Unsupported("annotation conclusion " + p)
                continue
            if p.startswith("http://www.w3.org/2003/11/swrl"):
                raise Unsupported("SWRL")
            self.graph.append((s, p, o))
        self.drop_annotated()
        for s, p, o in self.graph:
            self.index[s][p].append(o)
            self.incoming[o] += 1
        # Properties not declared here (say, in a conclusion) are recognized by their use.
        self.data = {s for s, p, o in graph if p == TYPE and o == OWL + "DatatypeProperty"} | {
            OWL + "topDataProperty", OWL + "bottomDataProperty"}
        self.data |= {p for s, p, o in self.graph if isinstance(o, Literal)
                      and not p.startswith((RDF, RDFS, OWL, XSD))}
        if self.data & self.roles:
            raise Unsupported("property with both object and data values")
        # Datatype definitions (OWL 2 DL requires them to be acyclic); the conclusions use those of
        # the premises
        self.defs = {}
        self.defined_ranges = {}
        for s, p, o in self.graph:
            if p == OWL + "equivalentClass" and s in self.datatypes and not blank(s):
                if s in self.defs or conclusion:
                    raise Unsupported("datatype definition")
                self.defs[s] = o
                self.used.add((s, p, o))

    def drop_annotated(self):
        """An annotated axiom repeats its main triple. Its annotations are already gone."""
        kinds = {s: o for s, p, o in self.graph if p == TYPE and o in (OWL + "Axiom", OWL + "Annotation")}
        nodes = set(kinds)
        triples = set(self.graph)
        extra = []
        for node in nodes:
            parts = {p: o for s, p, o in self.graph if s == node and p != TYPE}
            size = sum(s == node for s, _, _ in self.graph)
            main = tuple(parts.get(p) for p in REIFIED)
            # An annotation of an annotation points at the reified axiom or annotation.
            if (size != 4 or set(parts) != set(REIFIED) or (
                    kinds[node] == OWL + "Annotation" and main[1] not in self.annotation_properties
                    and not blank(main[0] or ""))):
                raise Unsupported("annotated axiom")
            # An annotated axiom is an axiom. Some writers give its expression a copy of the
            # blank nodes instead of repeating the main triple, so assert it from the reification.
            if kinds[node] == OWL + "Axiom" and main not in triples and main[1] not in self.annotation_properties:
                extra.append(main)
        self.graph = [t for t in self.graph if t[0] not in nodes] + extra

    def one(self, s, p):
        vals = self.index[s][p]
        if len(vals) != 1:
            raise Unsupported("expected one " + p)
        self.used.add((s, p, vals[0]))
        return vals[0]

    def items(self, head):
        seen = set()
        while head != RDF + "nil":
            if head in seen:
                raise Unsupported("cyclic RDF list")
            seen.add(head)
            yield self.one(head, RDF + "first")
            head = self.one(head, RDF + "rest")

    def nominal(self, x):
        if isinstance(x, Literal):
            raise Unsupported("datatype value")
        if blank(x) and self.conclusion:
            raise Unsupported("anonymous individual in conclusion")
        return ["nom", x]

    def role(self, x):
        """A named property or an anonymous owl:inverseOf expression."""
        if not blank(x):
            return named(x)
        if set(self.index[x]) - {TYPE} != {OWL + "inverseOf"}:
            raise Unsupported("anonymous property")
        r = named(self.one(x, OWL + "inverseOf"))
        self.inverses.add(r)
        return "inverse " + r

    def value(self, x):
        if not isinstance(x, Literal):
            raise Unsupported("individual as data value")
        return datatypes.value(datatypes.literal(x.text, x.datatype, x.lang))

    def filler(self, r, x, path=()):
        return self.data_range(x, path) if r in self.data else self.concept(x, path)

    def data_range(self, x, path=()):
        if isinstance(x, Literal):
            raise Unsupported("literal as data range")
        if x in self.defined_ranges:
            return self.defined_ranges[x]
        if x in path:
            raise Unsupported("cyclic data range")
        if not blank(x):
            return self.data_range(self.defs[x], path + (x,)) if x in self.defs else datatypes.datatype(x)
        path += (x,)
        ops = set(self.index[x]) - {TYPE}
        if ops == {OWL + "onDatatype", OWL + "withRestrictions"}:
            facets = []
            for node in self.items(self.one(x, OWL + "withRestrictions")):
                (facet, _), = self.index[node].items()
                v = self.one(node, facet)
                if not isinstance(v, Literal):
                    raise Unsupported("facet value")
                facets.append((facet, datatypes.literal(v.text, v.datatype, v.lang)))
            base = self.one(x, OWL + "onDatatype")
            if not blank(base) and base not in self.defs:
                return datatypes.restriction(base, facets)
            # Not OWL 2 DL, but common: a restriction of a restriction. The facets apply to the
            # built-in datatype at the root.
            root, seen = base, set(path)
            while blank(root) or root in self.defs:
                if root in seen:
                    raise Unsupported("cyclic data range")
                seen.add(root)
                if not blank(root):
                    root = self.defs[root]
                elif set(self.index[root]) - {TYPE} == {OWL + "onDatatype", OWL + "withRestrictions"}:
                    root = self.index[root][OWL + "onDatatype"][0]
                else:
                    raise Unsupported("restriction of a data range")
            return datatypes.restriction(root, facets, self.data_range(base, path))
        if len(ops) != 1:
            raise Unsupported("data range constructor")
        op = ops.pop()
        o = self.one(x, op)
        if op == OWL + "oneOf":
            return fold("or", list(map(self.value, self.items(o))))
        if op in (OWL + "datatypeComplementOf", OWL + "complementOf"):
            return datatypes.complement(self.data_range(o, path))
        if op in (OWL + "unionOf", OWL + "intersectionOf"):
            return fold("or" if op == OWL + "unionOf" else "and",
                        [self.data_range(a, path) for a in self.items(o)])
        raise Unsupported("data range constructor " + op)

    def concept(self, x, path=()):
        if x in (OWL + "Thing", OWL + "Nothing"):
            return TOP if x == OWL + "Thing" else BOT
        if isinstance(x, Literal) or x.startswith(XSD) or x == RDFS + "Literal" or x in self.datatypes:
            raise Unsupported("datatype range")
        if not blank(x):
            return ["atom", x]
        if x in path:
            raise Unsupported("cyclic class expression")
        ops = (BOOL | FACETS).intersection(self.index[x])
        if len(ops) != 1:
            raise Unsupported("ambiguous or missing anonymous class constructor")
        p = next(iter(ops))
        return self.expression(x, p, self.one(x, p), path + (x,))

    def expression(self, x, p, o, path):
        if p == OWL + "complementOf":
            return ["neg", self.concept(o, path)]
        if p == OWL + "oneOf":
            return fold("or", [self.nominal(a) for a in self.items(o)])
        if p in BOOL:
            return fold("and" if p == OWL + "intersectionOf" else "or",
                        [self.concept(a, path) for a in self.items(o)])
        r = self.role(self.one(x, OWL + "onProperty"))
        if p == OWL + "hasSelf":
            if not isinstance(o, Literal) or o.text.strip() not in ("true", "1"):
                raise Unsupported("hasSelf value")
            return ["self", r]
        if p == OWL + "hasValue":
            return ["ex", r, self.value(o) if r in self.data else self.nominal(o)]
        if p in (OWL + "someValuesFrom", OWL + "allValuesFrom"):
            return ["ex" if p == OWL + "someValuesFrom" else "all", r, self.filler(r, o, path)]
        if not isinstance(o, Literal):
            raise Unsupported("cardinality literal")
        n = datatypes.cardinality(o.text, o.datatype, o.lang)
        lo, hi = ["min", n, r], ["max", n, r]
        if "ualifiedCardinality" in p:
            c = self.filler(r, self.one(x, OWL + ("onDataRange" if r in self.data else "onClass")), path)
            lo, hi = lo + [c], hi + [c]
        if p in (OWL + "cardinality", OWL + "qualifiedCardinality"):
            return ["and", lo, hi]
        return lo if p in (OWL + "minCardinality", OWL + "minQualifiedCardinality") else hi

    def anonymous_roots(self):
        """Anonymous individuals of a conclusion that nothing else mentions."""
        for x in list(self.index):
            if not blank(x) or self.incoming[x]:
                continue
            types = [o for o in self.index[x][TYPE] if o not in self.declarations]
            facts = [p for p in self.index[x] if not p.startswith((RDF, RDFS, OWL, XSD))]
            special = any(o.startswith((RDF, RDFS, OWL)) and o not in self.classes
                          and o not in (OWL + "Thing", OWL + "Nothing") for o in types)
            if (types or facts) and not special and not (BOOL | FACETS).intersection(self.index[x]):
                yield x

    def target(self, obj, path=(), root=False):
        # An unshared tree of existential variables in a conclusion is a concept.
        if isinstance(obj, Literal):
            return self.value(obj)
        if not self.conclusion or not blank(obj):
            return self.nominal(obj)
        if obj in path or self.incoming[obj] != (0 if root else 1):
            raise Unsupported("shared or cyclic anonymous conclusion individual")
        terms = []
        for p, values in self.index[obj].items():
            for o in values:
                self.used.add((obj, p, o))
                if p == TYPE and o not in self.declarations:
                    terms.append(self.concept(o))
                elif not p.startswith((RDF, RDFS, OWL)):
                    terms.append(["ex", p, self.target(o, path + (obj,))])
                else:
                    raise Unsupported("anonymous conclusion predicate " + p)
        return fold("and", terms)

    def axioms(self):
        out = []

        def sub(c, d):
            out.append(["sub", c, d])

        def equiv(c, d):
            sub(c, d)
            sub(d, c)

        for s, p, o in self.graph:
            if p == OWL + "equivalentClass" and s in self.defs:
                continue
            if p in STRUCT or p in BOOL | FACETS:
                if not blank(s) and p in BOOL | FACETS:
                    equiv(self.concept(s), self.expression(s, p, o, ()))
                    self.used.add((s, p, o))
                continue
            if p == TYPE:
                if o in self.declarations:
                    continue
                if o == OWL + "AllDifferent":
                    fields = {OWL + "distinctMembers", OWL + "members"} & set(self.index[s])
                    if len(fields) != 1:
                        raise Unsupported("members of owl:AllDifferent")
                    members = self.items(self.one(s, fields.pop()))
                    for a, c in distinct([self.nominal(m) for m in members]):
                        sub(a, c)
                elif o in (OWL + "AllDisjointClasses", OWL + "AllDisjointProperties"):
                    members = self.items(self.one(s, OWL + "members"))
                    for a, b in combinations(members, 2):
                        if o == OWL + "AllDisjointClasses":
                            sub(self.concept(a), ["neg", self.concept(b)])
                        else:
                            out.append(["disj", self.role(a), self.role(b)])
                elif o == OWL + "NegativePropertyAssertion":
                    a, r = (self.one(s, OWL + f) for f in ("sourceIndividual", "assertionProperty"))
                    if r in self.data:
                        b = self.value(self.one(s, OWL + "targetValue"))
                    else:
                        b = self.nominal(self.one(s, OWL + "targetIndividual"))
                    sub(self.nominal(a), ["neg", ["ex", self.role(r), b]])
                elif o == OWL + "ReflexiveProperty":
                    sub(TOP, ["self", self.role(s)])
                elif o == OWL + "IrreflexiveProperty":
                    sub(TOP, ["neg", ["self", self.role(s)]])
                elif o == OWL + "AsymmetricProperty":
                    self.inverses.add(named(s))
                    out.append(["disj", s, "inverse " + s])
                elif o == OWL + "TransitiveProperty":
                    # A property is transitive exactly when its inverse is.
                    out.append(["trans", self.role(s).removeprefix("inverse ")])
                elif o == OWL + "SymmetricProperty":
                    r = self.role(s).removeprefix("inverse ")
                    out.append(["inv", r, r])
                elif o == OWL + "FunctionalProperty":
                    sub(TOP, ["max", 1, self.role(s)])
                elif o == OWL + "InverseFunctionalProperty":
                    if s in self.data:
                        raise Unsupported("inverse-functional data property")
                    r = self.role(s)
                    if r.startswith("inverse "):
                        sub(TOP, ["max", 1, r.removeprefix("inverse ")])
                    else:
                        self.inverses.add(r)
                        sub(TOP, ["max", 1, "inverse " + r])
                elif (o.startswith((RDF, RDFS, OWL)) and o not in self.classes
                      and o not in (OWL + "Thing", OWL + "Nothing")):
                    raise Unsupported("type " + o)
                elif not (self.conclusion and blank(s)):
                    sub(self.nominal(s), self.concept(o))
                else:
                    continue
            elif p == RDFS + "subClassOf":
                sub(self.concept(s), self.concept(o))
            elif p == OWL + "equivalentClass":
                equiv(self.concept(s), self.concept(o))
            elif p == OWL + "disjointWith":
                sub(self.concept(s), ["neg", self.concept(o)])
            elif p in (RDFS + "subPropertyOf", OWL + "equivalentProperty"):
                r, t = self.role(s), self.role(o)
                out.append(["incl", r, t])
                if p == OWL + "equivalentProperty":
                    out.append(["incl", t, r])
            elif p == OWL + "disjointUnionOf":
                members = [self.concept(c) for c in self.items(o)]
                equiv(self.concept(s), fold("or", members))
                for a, b in combinations(members, 2):
                    sub(a, ["neg", b])
            elif p == OWL + "hasKey":
                if self.conclusion:
                    raise Unsupported("key in conclusion")
                props = [self.role(r) for r in self.items(o)]
                if not props:
                    raise Unsupported("empty key")
                self.keys.append((self.concept(s), [r for r in props if r not in self.data],
                                  [r for r in props if r in self.data]))
            elif p == OWL + "propertyDisjointWith":
                out.append(["disj", self.role(s), self.role(o)])
            elif p == OWL + "propertyChainAxiom":
                rs = [self.role(r) for r in self.items(o)]
                if len(rs) < 2:
                    raise Unsupported("role chain of length below two")
                out.append(["chain", rs, self.role(s)])
            elif p == OWL + "inverseOf" and blank(s):
                continue  # a property expression; it must be used by some axiom
            elif p == OWL + "inverseOf":
                out.append(["inv", named(s), named(o)])
            elif p == RDFS + "domain":
                sub(["ex", self.role(s), TOP], self.concept(o))
            elif p == RDFS + "range":
                r = self.role(s)
                sub(TOP, ["all", r, self.filler(r, o)])
            elif p == OWL + "sameAs":
                sub(self.nominal(s), self.nominal(o))
            elif p == OWL + "differentFrom":
                sub(self.nominal(s), ["neg", self.nominal(o)])
            elif p.startswith((RDF, RDFS, OWL)) and p not in self.roles:
                raise Unsupported("predicate " + p)
            elif self.conclusion and blank(s):
                continue
            else:
                sub(self.nominal(s), ["ex", p, self.target(o)])
            self.used.add((s, p, o))

        if self.conclusion:
            for x in self.anonymous_roots():
                c = self.target(x, root=True)
                if c != TOP:  # there is always some object
                    sub(TOP, ["ex", UNIVERSAL, c])
        # A class expression outside any axiom asserts nothing, but it must be readable. In OWL 1
        # it is EquivalentClasses(C) with one class (WebOnt I5.26-010), true in every model.
        for x in list(self.index):
            if blank(x) and not self.incoming[x] and (BOOL | FACETS).intersection(self.index[x]):
                self.concept(x)
        for s, p, o in self.graph:
            if (s, p, o) not in self.used and not (p == TYPE and o in self.declarations):
                if p in STRUCT | BOOL | FACETS:
                    raise Unsupported("standalone expression or list " + p)
                raise Unsupported("unmapped assertion " + p)
        return out


def simplify(c):
    """Drop trivial parts of a concept, such as ≥0 r and ⊤ in a conjunction."""
    if c[0] in ("and", "or"):
        x, y = simplify(c[1]), simplify(c[2])
        unit, zero = (TOP, BOT) if c[0] == "and" else (BOT, TOP)
        if zero in (x, y):
            return zero
        return y if x == unit or x == y else x if y == unit else [c[0], x, y]
    if c[0] == "min" and c[1] == 0:
        return TOP
    if c[0] in ("neg", "ex", "all"):
        c = c[:-1] + [simplify(c[-1])]
        return BOT if c == ["neg", TOP] else TOP if c in (["neg", BOT], ["all", c[1], TOP]) else c
    return c[:3] + [simplify(c[3])] if c[0] in ("min", "max") and len(c) == 4 else c


def unique(axioms):
    """The axioms without repetitions, in their order."""
    return list({json.dumps(x): x for x in axioms}.values())


def problem(premises, conclusions=None, owl2=False, headers=None):
    """HEADERS says what an owl:Ontology triple in a conclusion claims. "ignore": nothing, as in the
    OWL 2 Direct Semantics. "rdf" (the default without OWL2): that such an ontology exists, as in
    OWL 1, where a test may hinge on it."""
    annotations = {s for s, p, o in premises + (conclusions or [])
                   if p == TYPE and o == OWL + "AnnotationProperty"}
    headers = headers or ("ignore" if owl2 else "rdf")
    unproved = False
    if conclusions and headers == "rdf":
        have = {s for s, p, o in premises if p == TYPE and o == OWL + "Ontology"}
        for s, p, o in conclusions:
            if p == TYPE and o == OWL + "Ontology" and not (s in have or (blank(s) and have)):
                unproved = True
    kb = Mapping(premises, annotations, False, owl2)
    query = Mapping(conclusions or [], annotations, True, owl2)
    # Property types may be declared in either document.
    kb.data = query.data = kb.data | query.data
    # Expand in the defining graph. A blank node naming the range
    # belongs to the premises, even when the query uses its name.
    query.defined_ranges = {name: kb.data_range(name) for name in kb.defs}
    if kb.data & (kb.roles | query.roles):
        raise Unsupported("property with both object and data values")
    axioms, goals = kb.axioms(), query.axioms()
    axioms += expand_keys(kb.keys, axioms + goals, kb.inverses)
    # Fresh inverse roles are definitional extensions, including for query-only roles.
    for r in sorted(kb.inverses | query.inverses):
        axioms.append(["inv", r, "inverse " + r])
    axioms = drop_trivial_top(drop_top_data(axioms))
    goals = drop_top_data(goals)
    axioms += builtins(axioms + goals)
    # Imports can repeat an axiom many times
    axioms = [["sub", simplify(x[1]), simplify(x[2])] if x[0] == "sub" else x for x in axioms]
    axioms = unique(x for x in axioms if x[0] != "sub" or (x[2] != TOP and x[1] != BOT))
    axioms, goals = datatypes.separate(axioms, goals, used_data(kb.data, axioms + goals))
    if unproved:
        # The premises state no such ontology, so only an inconsistent KB entails it.
        goals = goals + [["sub", TOP, BOT]]
    return {"premises": axioms, "conclusions": None if conclusions is None else goals}

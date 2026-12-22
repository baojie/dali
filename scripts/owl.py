"""Map the object fragment of OWL RDF graphs to the normalized Lean input."""
from collections import Counter, defaultdict
from itertools import combinations
import re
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
          OWL + "assertionProperty", OWL + "targetIndividual"}
REIFIED = [OWL + x for x in ("annotatedSource", "annotatedProperty", "annotatedTarget")]
UNIVERSAL, EMPTY = OWL + "topObjectProperty", OWL + "bottomObjectProperty"
METADATA = {RDFS + x for x in ("comment", "label", "seeAlso", "isDefinedBy")} | {
    OWL + x for x in ("versionInfo", "priorVersion", "backwardCompatibleWith", "incompatibleWith")}
DECL = {OWL + x for x in ("Ontology", "Class", "ObjectProperty", "Restriction",
                          "AnnotationProperty", "NamedIndividual")} | {RDF + "List"}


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
    if EMPTY in names:
        out.append(["sub", TOP, ["all", EMPTY, BOT]])
    return out


class Mapping:
    def __init__(self, graph, annotations, conclusion):
        self.conclusion = conclusion
        self.index = defaultdict(lambda: defaultdict(list))
        self.graph = []
        self.incoming = Counter()
        self.used = set()
        self.inverses = set()
        self.classes = {s for s, p, o in graph if p == TYPE and o == OWL + "Class"}
        self.roles = {s for s, p, o in graph if p == TYPE and o == OWL + "ObjectProperty"}
        for s, p, o in graph:
            if conclusion and p == TYPE and o == OWL + "Ontology":
                raise Unsupported("owl:Ontology in conclusion")
            if p in METADATA or p in annotations:
                if conclusion:
                    raise Unsupported("annotation conclusion " + p)
                continue
            if p == TYPE and o in {OWL + "DatatypeProperty", OWL + "DataRange", RDFS + "Datatype"}:
                raise Unsupported("datatype " + o)
            if p.startswith("http://www.w3.org/2003/11/swrl"):
                raise Unsupported("SWRL")
            self.graph.append((s, p, o))
        self.drop_annotated()
        for s, p, o in self.graph:
            self.index[s][p].append(o)
            self.incoming[o] += 1

    def drop_annotated(self):
        """An annotated axiom repeats its main triple. Its annotations are already gone."""
        nodes = {s for s, p, o in self.graph if p == TYPE and o == OWL + "Axiom"}
        triples = set(self.graph)
        for node in nodes:
            parts = {p: o for s, p, o in self.graph if s == node and p != TYPE}
            size = sum(s == node for s, _, _ in self.graph)
            if (size != 4 or set(parts) != set(REIFIED)
                    or tuple(parts[p] for p in REIFIED) not in triples):
                raise Unsupported("annotated axiom")
        self.graph = [t for t in self.graph if t[0] not in nodes]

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

    def concept(self, x, path=()):
        if x in (OWL + "Thing", OWL + "Nothing"):
            return TOP if x == OWL + "Thing" else BOT
        if isinstance(x, Literal) or x.startswith(XSD) or x == RDFS + "Literal":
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
            return ["ex", r, self.nominal(o)]
        if p in (OWL + "someValuesFrom", OWL + "allValuesFrom"):
            return ["ex" if p == OWL + "someValuesFrom" else "all", r, self.concept(o, path)]
        if not isinstance(o, Literal) or not re.fullmatch(r"\+?[0-9]+", o.text.strip()):
            raise Unsupported("cardinality literal")
        if o.lang or o.datatype not in ("", XSD + "int", XSD + "integer", XSD + "nonNegativeInteger"):
            raise Unsupported("cardinality datatype " + o.datatype)
        n = int(o.text)
        lo, hi = ["min", n, r], ["max", n, r]
        if "ualifiedCardinality" in p:
            c = self.concept(self.one(x, OWL + "onClass"), path)
            lo, hi = lo + [c], hi + [c]
        if p in (OWL + "cardinality", OWL + "qualifiedCardinality"):
            return ["and", lo, hi]
        return lo if p in (OWL + "minCardinality", OWL + "minQualifiedCardinality") else hi

    def target(self, obj, path=()):
        # An unshared tree of existential variables in a conclusion is a concept.
        if not self.conclusion or not blank(obj):
            return self.nominal(obj)
        if obj in path or self.incoming[obj] != 1:
            raise Unsupported("shared or cyclic anonymous conclusion individual")
        terms = []
        for p, values in self.index[obj].items():
            for o in values:
                self.used.add((obj, p, o))
                if p == TYPE and o not in DECL:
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
            if p in STRUCT or p in BOOL | FACETS:
                if not blank(s) and p in BOOL | FACETS:
                    equiv(self.concept(s), self.expression(s, p, o, ()))
                    self.used.add((s, p, o))
                continue
            if p == TYPE:
                if o in DECL:
                    continue
                if o == OWL + "AllDifferent":
                    fields = {OWL + "distinctMembers", OWL + "members"} & set(self.index[s])
                    if len(fields) != 1:
                        raise Unsupported("members of owl:AllDifferent")
                    members = self.items(self.one(s, fields.pop()))
                    for a, b in combinations(members, 2):
                        sub(self.nominal(a), ["neg", self.nominal(b)])
                elif o in (OWL + "AllDisjointClasses", OWL + "AllDisjointProperties"):
                    members = self.items(self.one(s, OWL + "members"))
                    for a, b in combinations(members, 2):
                        if o == OWL + "AllDisjointClasses":
                            sub(self.concept(a), ["neg", self.concept(b)])
                        else:
                            out.append(["disj", self.role(a), self.role(b)])
                elif o == OWL + "NegativePropertyAssertion":
                    a, r, b = (self.one(s, OWL + f) for f in (
                        "sourceIndividual", "assertionProperty", "targetIndividual"))
                    sub(self.nominal(a), ["neg", ["ex", self.role(r), self.nominal(b)]])
                elif o == OWL + "ReflexiveProperty":
                    sub(TOP, ["self", self.role(s)])
                elif o == OWL + "IrreflexiveProperty":
                    sub(TOP, ["neg", ["self", self.role(s)]])
                elif o == OWL + "AsymmetricProperty":
                    self.inverses.add(named(s))
                    out.append(["disj", s, "inverse " + s])
                elif o == OWL + "TransitiveProperty":
                    out.append(["trans", named(s)])
                elif o == OWL + "SymmetricProperty":
                    out.append(["inv", named(s), s])
                elif o == OWL + "FunctionalProperty":
                    sub(TOP, ["max", 1, named(s)])
                elif o == OWL + "InverseFunctionalProperty":
                    self.inverses.add(named(s))
                    sub(TOP, ["max", 1, "inverse " + s])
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
                out.append(["incl", named(s), named(o)])
                if p == OWL + "equivalentProperty":
                    out.append(["incl", o, s])
            elif p == OWL + "disjointUnionOf":
                members = [self.concept(c) for c in self.items(o)]
                equiv(self.concept(s), fold("or", members))
                for a, b in combinations(members, 2):
                    sub(a, ["neg", b])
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
                sub(["ex", named(s), TOP], self.concept(o))
            elif p == RDFS + "range":
                sub(TOP, ["all", named(s), self.concept(o)])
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

        for s, p, o in self.graph:
            if (s, p, o) not in self.used and not (p == TYPE and o in DECL):
                if p in STRUCT | BOOL | FACETS:
                    raise Unsupported("standalone expression or list " + p)
                raise Unsupported("unmapped assertion " + p)
        return out


def problem(premises, conclusions=None):
    annotations = {s for s, p, o in premises + (conclusions or [])
                   if p == TYPE and o == OWL + "AnnotationProperty"}
    kb = Mapping(premises, annotations, False)
    query = Mapping(conclusions or [], annotations, True)
    axioms, goals = kb.axioms(), query.axioms()
    # Fresh inverse roles are definitional extensions, including for query-only roles.
    for r in sorted(kb.inverses | query.inverses):
        axioms.append(["inv", r, "inverse " + r])
    axioms += builtins(axioms + goals)
    return {"premises": axioms, "conclusions": None if conclusions is None else goals}

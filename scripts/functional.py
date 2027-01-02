"""An independent OWL Functional Syntax path for the supported fragment."""
from itertools import combinations
import re

import datatypes
from owl import EMPTY_DATA, TOP_DATA, drop_top_data, TOP, BOT, builtins, distinct, drop_trivial_top, expand_keys, fold, used_data
from rdfxml import OWL, RDF, RDFS, XSD, Unsupported

TOKEN = re.compile(r'\s+|#[^\n]*|<[^<>\s]*>|"(?:[^"\\]|\\.)*"(?:@[\w-]+|\^\^(?:<[^<>\s]*>|[^()<>"=\s]+))?|[()=]|[^()<>"=\s]+')
BUILTINS = {"owl:": OWL, "rdf:": RDF, "rdfs:": RDFS, "xsd:": XSD}


def parse(src):
    stack, out, end = [], [], 0
    for m in TOKEN.finditer(src):
        if m.start() != end:
            raise Unsupported("functional syntax token")
        end = m.end()
        token = m.group()
        if token.isspace() or token.startswith("#"):
            continue
        if token == "(":
            if stack and stack[-1][0] == "HasKey" and out and (
                    not isinstance(out[-1], str) or ":" in out[-1]):
                op = ""  # a property list of HasKey
            elif not out or not isinstance(out[-1], str):
                raise Unsupported("functional syntax list")
            else:
                op = out.pop()
            stack.append((op, out))
            out = []
        elif token == ")":
            if not stack:
                raise Unsupported("unexpected closing parenthesis")
            op, parent = stack.pop()
            parent.append((op, out))
            out = parent
        else:
            out.append(token)
    if stack or end != len(src) or not out or not isinstance(out[-1], tuple) or out[-1][0] != "Ontology":
        raise Unsupported("functional syntax ontology")
    prefix = BUILTINS.copy()
    for entry in out[:-1]:
        match entry:
            case ("Prefix", [str(p), "=", str(v)]) if p.endswith(":") and v.startswith("<"):
                prefix[p] = v[1:-1]
            case _:
                raise Unsupported("functional syntax prefix")
    return prefix, out[-1][1]


def expand(parsed):
    """The same tree with every prefixed name written as a full IRI."""
    prefix, entries = parsed

    def full(x):
        if isinstance(x, tuple):
            return (x[0], [full(a) for a in x[1]])
        if x.startswith(("<", '"', "_:")) or x == "=" or x.isdecimal():
            if x.startswith('"'):
                m = re.fullmatch(r'("(?:[^"\\]|\\.)*")\^\^([^<].*)', x, re.S)
                if m:
                    return m[1] + "^^" + full(m[2])
            return x
        p, sep, name = x.partition(":")
        if not sep or p + ":" not in prefix:
            return x
        return "<" + prefix[p + ":"] + name + ">"

    return BUILTINS.copy(), [full(x) for x in entries]


def write(parsed):
    prefix, entries = parsed

    def render(term):
        if isinstance(term, str):
            return term
        op, args = term
        return op + "(" + " ".join(map(render, args)) + ")"

    declarations = [f"Prefix({p}=<{v}>)" for p, v in prefix.items() if BUILTINS.get(p) != v]
    return "\n".join(declarations + [render(("Ontology", entries))])


def translate(src, inverses, objects, data, keys=None, defs=None, classify=False):
    """DEFS collects the datatype definitions of the premises (OWL 2 DL requires them to be
    acyclic), and the conclusions use them."""
    prefix, entries = parse(src)
    ranges = []
    result = []
    defs = {} if defs is None else defs

    def iri(x):
        if not isinstance(x, str):
            raise Unsupported(x[0])
        if x.startswith("<"):
            s = x[1:-1]
        else:
            p, sep, name = x.partition(":")
            if not sep or p + ":" not in prefix:
                raise Unsupported("functional syntax name " + x)
            s = prefix[p + ":"] + name
        if not s:
            raise Unsupported("empty IRI")
        return s

    def role(x):
        match x:
            case ("ObjectInverseOf", [r]):
                name = iri(r)
                objects.add(name)
                inverses.add(name)
                return "inverse " + name
            case _:
                objects.add(iri(x))
                return iri(x)

    def data_role(x):
        data.add(iri(x))
        return iri(x)

    def literal(x):
        m = re.fullmatch(r'"(.*)"(?:@([\w-]+)|\^\^(.+))?', x, re.S) if isinstance(x, str) else None
        if not m:
            raise Unsupported("literal")
        text = re.sub(r"\\(.)", r"\1", m[1], flags=re.S)
        return datatypes.literal(text, iri(m[3]) if m[3] else "", m[2] or "")

    def data_range(x, path=()):
        if isinstance(x, str):
            name = iri(x)
            if name in defs:
                if name in path:
                    raise Unsupported("cyclic datatype definition")
                return data_range(defs[name], path + (name,))
            return datatypes.datatype(name)
        match x:
            case ("DataComplementOf", [c]):
                return datatypes.complement(data_range(c, path))
            case ("DataOneOf", xs):
                return fold("or", [datatypes.value(literal(v)) for v in xs])
            case ("DataUnionOf" | "DataIntersectionOf", xs):
                return fold("or" if x[0] == "DataUnionOf" else "and", [data_range(c, path) for c in xs])
            case ("DatatypeRestriction", [base, *facets]) if len(facets) % 2 == 0:
                return datatypes.restriction(iri(base), [
                    (iri(f), literal(v)) for f, v in zip(facets[::2], facets[1::2])])
            case _:
                raise Unsupported(x[0])

    def nom(x):
        if isinstance(x, str) and x.startswith("_:"):
            if keys is None:
                raise Unsupported("anonymous individual in conclusion")
            return ["nom", x]
        return ["nom", iri(x)]

    def concept(x):
        if isinstance(x, str):
            name = iri(x)
            return {OWL + "Thing": TOP, OWL + "Nothing": BOT}.get(name, ["atom", name])
        match x:
            case ("ObjectComplementOf", [c]):
                return ["neg", concept(c)]
            case ("ObjectOneOf", xs):
                return fold("or", list(map(nom, xs)))
            case ("ObjectUnionOf" | "ObjectIntersectionOf", xs):
                return fold("or" if x[0] == "ObjectUnionOf" else "and", list(map(concept, xs)))
            case ("ObjectHasValue", [r, a]):
                return ["ex", role(r), nom(a)]
            case ("ObjectHasSelf", [r]):
                return ["self", role(r)]
            case ("ObjectSomeValuesFrom" | "ObjectAllValuesFrom", [r, c]):
                return ["ex" if x[0] == "ObjectSomeValuesFrom" else "all", role(r), concept(c)]
            case ("DataHasValue", [r, v]):
                return ["ex", data_role(r), datatypes.value(literal(v))]
            case ("DataSomeValuesFrom" | "DataAllValuesFrom", [r, c]):
                return ["ex" if x[0] == "DataSomeValuesFrom" else "all", data_role(r), data_range(c)]
            case ("ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
                  | "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality",
                  [str(n), r, *qualifier]) if n.isdecimal() and len(qualifier) < 2:
                is_data = x[0].startswith("Data")
                filler = list(map(data_range if is_data else concept, qualifier))
                r = data_role(r) if is_data else role(r)
                lo, hi = ["min", int(n), r] + filler, ["max", int(n), r] + filler
                return {"Min": lo, "Max": hi, "Exa": ["and", lo, hi]}[
                    x[0].removeprefix("Data").removeprefix("Object")[:3]]
            case _:
                raise Unsupported(x[0])

    def sub(c, d):
        result.append(["sub", c, d])

    # Optional ontology and version IRIs precede all the axioms.
    for _ in range(2):
        if entries and isinstance(entries[0], str):
            iri(entries.pop(0))
    if keys is None:
        entries = roll_up(entries, sub, role, concept, data_role, literal, nom)
    for entry in entries:
        if isinstance(entry, tuple) and entry[0] == "DatatypeDefinition":
            if keys is None:
                raise Unsupported("datatype definition in conclusion")
            args = [x for x in entry[1] if not (isinstance(x, tuple) and x[0] == "Annotation")]
            if len(args) != 2 or iri(args[0]) in defs:
                raise Unsupported("datatype definition")
            # Resolve the defining document's prefixes before a goal
            # with a different prefix map can use the definition.
            defs[iri(args[0])] = expand((prefix, [args[1]]))[1][0]
    if keys is not None:
        for name in defs:
            data_range("<" + name + ">")  # also reject unused cycles
    for entry in entries:
        if not isinstance(entry, tuple):
            raise Unsupported("unexpected token in ontology")
        op, args = entry
        args = [x for x in args if not (isinstance(x, tuple) and x[0] == "Annotation")]
        match op, args:
            case "DatatypeDefinition", _:
                continue
            case "Declaration", [(name, [_])] if name in (
                    "Class", "ObjectProperty", "NamedIndividual", "AnnotationProperty", "DataProperty", "Datatype"):
                continue
            case "Declaration", [(name, _)]:
                raise Unsupported(name)
            case "Annotation" | "AnnotationAssertion" | "SubAnnotationPropertyOf" | \
                    "AnnotationPropertyDomain" | "AnnotationPropertyRange", _:
                continue
            case "Import", _:
                raise Unsupported("unresolved import " + str(args[0]))
            case "SubClassOf", [a, b]:
                sub(concept(a), concept(b))
            case "ClassAssertion", [c, a]:
                sub(nom(a), concept(c))
            case "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion", [r, a, b]:
                target = ["ex", role(r), nom(b)]
                sub(nom(a), target if op == "ObjectPropertyAssertion" else ["neg", target])
            case "DifferentIndividuals", xs if len(xs) > 1:
                for a, c in distinct([nom(x) for x in xs]):
                    sub(a, c)
            case "EquivalentClasses" | "SameIndividual" | "DisjointClasses" | "DifferentIndividuals", xs if len(xs) > 1:
                convert = concept if op.endswith("Classes") else nom
                for a, b in combinations(map(convert, xs), 2):
                    if op in ("DisjointClasses", "DifferentIndividuals"):
                        sub(a, ["neg", b])
                    else:
                        sub(a, b)
                        sub(b, a)
            case "EquivalentClasses" | "SameIndividual" | "DisjointClasses" | "DifferentIndividuals", [x]:
                (concept if op.endswith("Classes") else nom)(x)  # true, but it must be readable
            case "ObjectPropertyRange", [r, c]:
                sub(TOP, ["all", role(r), concept(c)])
            case "ObjectPropertyDomain", [r, c]:
                sub(["ex", role(r), TOP], concept(c))
            case "TransitiveObjectProperty", [r]:
                result.append(["trans", role(r)])
            case "SymmetricObjectProperty", [r]:
                result.append(["inv", role(r), role(r)])
            case "InverseObjectProperties", [r, s]:
                result.append(["inv", role(r), role(s)])
            case "SubObjectPropertyOf", [("ObjectPropertyChain", rs), s]:
                if len(rs) < 2:
                    raise Unsupported("role chain of length below two")
                result.append(["chain", list(map(role, rs)), role(s)])
            case "DisjointUnion", [c, *cs] if len(cs) > 1:
                whole, parts = concept(c), list(map(concept, cs))
                sub(whole, fold("or", parts))
                sub(fold("or", parts), whole)
                for a, b in combinations(parts, 2):
                    sub(a, ["neg", b])
            case "EquivalentObjectProperties" | "DisjointObjectProperties", rs if len(rs) > 1:
                for r, s in combinations(map(role, rs), 2):
                    if op == "DisjointObjectProperties":
                        result.append(["disj", r, s])
                    else:
                        result.extend([["incl", r, s], ["incl", s, r]])
            case "ReflexiveObjectProperty", [r]:
                sub(TOP, ["self", role(r)])
            case "IrreflexiveObjectProperty", [r]:
                sub(TOP, ["neg", ["self", role(r)]])
            case "AsymmetricObjectProperty", [r]:
                result.append(["disj", role(r), role(("ObjectInverseOf", [r]))])
            case "DataPropertyAssertion" | "NegativeDataPropertyAssertion", [r, a, v]:
                target = ["ex", data_role(r), datatypes.value(literal(v))]
                sub(nom(a), target if op == "DataPropertyAssertion" else ["neg", target])
            case "SubDataPropertyOf", [r, s]:
                result.append(["incl", data_role(r), data_role(s)])
            case "EquivalentDataProperties" | "DisjointDataProperties", rs if len(rs) > 1:
                for r, s in combinations(map(data_role, rs), 2):
                    if op == "DisjointDataProperties":
                        result.append(["disj", r, s])
                    else:
                        result.extend([["incl", r, s], ["incl", s, r]])
            case "DataPropertyDomain", [r, c]:
                sub(["ex", data_role(r), TOP], concept(c))
            case "DataPropertyRange", [r, c]:
                if classify and isinstance(c, str):
                    ranges.append((iri(r), c))
                else:
                    sub(TOP, ["all", data_role(r), data_range(c)])
            case "FunctionalDataProperty", [r]:
                sub(TOP, ["max", 1, data_role(r)])
            case "HasKey", [c, ("", rs), ("", ds)] if rs or ds:
                if keys is None:
                    raise Unsupported("key in conclusion")
                keys.append((concept(c), list(map(role, rs)), list(map(data_role, ds))))
            case "SubObjectPropertyOf", [r, s]:
                result.append(["incl", role(r), role(s)])
            case "FunctionalObjectProperty", [r]:
                sub(TOP, ["max", 1, role(r)])
            case "InverseFunctionalObjectProperty", [r]:
                sub(TOP, ["max", 1, role(("ObjectInverseOf", [r]))])
            case _:
                raise Unsupported(op)
    if ranges:
        # Named-class classification only. If the only logical uses of
        # a data property are ranges, assign it the empty relation.
        # A punned individual with the same IRI keeps its interpretation.
        declared = {iri(a) for e in entries if isinstance(e, tuple) and e[0] == "Declaration"
                    for d in e[1] if isinstance(d, tuple) and d[0] == "Datatype" for a in d[1]}
        used = data | objects
        for r, c in ranges:
            name = iri(c)
            custom = name in declared and not name.startswith((OWL, XSD, RDF, RDFS))
            if r in used:
                data.add(r)
                sub(TOP, ["all", r, data_range(c)])
            elif not custom:
                data_range(c)  # validate built-in and undeclared names
    return result


def roll_up(entries, sub, role, concept, data_role, literal, nom):
    """Assertions on anonymous individuals of a conclusion become concepts: an unshared tree of
    existential variables. Return the other entries."""
    def anon(x):
        return isinstance(x, str) and x.startswith("_:")

    def plain(e):
        return [x for x in e[1] if not (isinstance(x, tuple) and x[0] == "Annotation")]

    rest, facts = [], []
    for e in entries:
        if isinstance(e, tuple) and e[0].startswith("Annotation"):
            continue  # no meaning in the direct semantics, so always entailed
        if isinstance(e, tuple) and any(anon(x) for x in plain(e)):
            if e[0] not in ("ClassAssertion", "ObjectPropertyAssertion", "DataPropertyAssertion"):
                raise Unsupported("anonymous individual in conclusion " + e[0])
            facts.append((e[0], plain(e)))
        else:
            rest.append(e)
    if not facts:
        return entries
    incoming = {}
    for op, args in facts:
        if op == "ObjectPropertyAssertion" and anon(args[2]):
            incoming[args[2]] = incoming.get(args[2], 0) + 1
    out = {}
    for op, args in facts:
        subject = args[1]
        out.setdefault(subject, [])
        if op == "ObjectPropertyAssertion" and anon(args[2]):
            out.setdefault(args[2], [])

    def build(x, path):
        if x in path or incoming.get(x, 0) > (1 if path else 0):
            raise Unsupported("shared or cyclic anonymous conclusion individual")
        terms = []
        for op, args in facts:
            if args[1] != x:
                continue
            if op == "ClassAssertion":
                terms.append(concept(args[0]))
            elif op == "DataPropertyAssertion":
                terms.append(["ex", data_role(args[0]), datatypes.value(literal(args[2]))])
            elif anon(args[2]):
                terms.append(["ex", role(args[0]), build(args[2], path + (x,))])
            else:
                terms.append(["ex", role(args[0]), nom(args[2])])
        return fold("and", terms)

    for op, args in facts:
        if op == "ObjectPropertyAssertion" and not anon(args[1]):
            sub(nom(args[1]), ["ex", role(args[0]), build(args[2], (args[1],))])
    for x in out:
        if anon(x) and not incoming.get(x):
            c = build(x, ())
            if c != TOP:
                sub(TOP, ["ex", OWL + "topObjectProperty", c])
    return rest


def merge(documents, imports):
    """One parse tree from documents and their imports, each given as (prefixes, entries) or as a
    function of an IRI that returns one. Blank nodes are scoped to their document."""
    seen, out = set(), []

    def visit(parsed, key):
        _, entries = expand(parsed)
        scope = "_:d" + str(len(seen)) + "_"

        def local(x):
            if isinstance(x, tuple):
                return (x[0], [local(a) for a in x[1]])
            return scope + x[2:] if x.startswith("_:") else x

        for e in entries:
            if isinstance(e, str):
                continue
            if e[0] == "Import":
                target = e[1][0][1:-1]
                if target not in seen:
                    seen.add(target)
                    visit(imports(target), target)
            else:
                out.append(local(e))

    for i, d in enumerate(documents):
        seen.add("document " + str(i))
        visit(d, None)
    return BUILTINS.copy(), out


def normalize(premises, conclusions=None, *, classify=False):
    if classify and conclusions is not None:
        raise ValueError("classification has no property goals")
    inverses, objects, data = set(), set(), {EMPTY_DATA, TOP_DATA}
    keys, defs = [], {}
    kb = translate(premises, inverses, objects, data, keys, defs, classify)
    goals = None if conclusions is None else translate(conclusions, inverses, objects, data, None, defs)
    kb.extend(expand_keys(keys, kb + (goals or []), inverses))
    if objects & data:
        raise Unsupported("property with both object and data values")
    kb.extend(["inv", r, "inverse " + r] for r in sorted(inverses))
    kb = drop_trivial_top(drop_top_data(kb))
    if goals is not None:
        goals = drop_top_data(goals)
    kb.extend(builtins(kb + (goals or [])))
    kb, query = datatypes.separate(kb, goals or [], used_data(data, kb + (goals or [])))
    return {"premises": kb, "conclusions": None if goals is None else query}

def problem(premises, conclusions=None, *, classify=False):
    task = normalize(premises, conclusions, classify=classify)
    other = normalize(write(parse(premises)), None if conclusions is None else write(parse(conclusions)),
                      classify=classify)
    if task != other:
        raise RuntimeError("Functional Syntax round trip changed the normalized task")
    return task

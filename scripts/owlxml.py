"""OWL 2 XML Serialization, read into and written from the parse tree of functional.parse."""
import re
import xml.etree.ElementTree as ET

import functional
from rdfxml import RDF, Unsupported, resolve

NS = "http://www.w3.org/2002/07/owl#"
XMLNS = "http://www.w3.org/XML/1998/namespace"
ENTITIES = {"Class", "Datatype", "ObjectProperty", "DataProperty", "AnnotationProperty",
            "NamedIndividual"}
CARDINALITY = {k + x + "Cardinality" for k in ("Object", "Data") for x in ("Min", "Max", "Exact")}


def absolute(base, ref):
    """RFC 3986 resolution, except that a relative name against a base ending in '#' is appended:
    the OWL API writes IRI="Thing" under xml:base="...owl#" and means owl:Thing."""
    if base.endswith("#") and ref and not ref.startswith("#") and ":" not in ref.split("/")[0]:
        return base + ref
    return resolve(base, ref)


def local(tag):
    if not tag.startswith("{" + NS + "}"):
        raise Unsupported("OWL/XML element " + tag)
    return tag[len(NS) + 2:]


def quote(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def literal(e):
    text = e.text or ""
    lang = e.get("{" + XMLNS + "}lang")
    dt = e.get("datatypeIRI")
    if lang:
        return quote(text) + "@" + lang
    if dt and dt != RDF + "PlainLiteral":
        return quote(text) + "^^<" + dt + ">"
    return quote(text)


def name(e, prefix, base=""):
    """An entity, IRI or abbreviated IRI as a functional-syntax token."""
    if e.get("IRI") is not None:
        return "<" + absolute(base, e.get("IRI")) + ">"
    if e.get("abbreviatedIRI") is not None:
        p, sep, _ = e.get("abbreviatedIRI").partition(":")
        if not sep or p + ":" not in prefix:
            raise Unsupported("OWL/XML abbreviated IRI " + e.get("abbreviatedIRI"))
        return e.get("abbreviatedIRI")
    raise Unsupported("OWL/XML entity without IRI")


def read(source, document=""):
    """Return (prefixes, entries) as functional.parse does."""
    root = ET.fromstring(source)
    base = resolve(document, root.get("{" + XMLNS + "}base", ""))
    if local(root.tag) != "Ontology":
        raise Unsupported("OWL/XML root")
    prefix = functional.BUILTINS.copy()
    for e in root:
        if local(e.tag) == "Prefix":
            prefix[e.get("name", "") + ":"] = e.get("IRI")

    def term(e, declared=False):
        op = local(e.tag)
        if op in ENTITIES:
            n = name(e, prefix, base)
            return (op, [n]) if declared else n
        if op in ("IRI", "AbbreviatedIRI"):
            text = (e.text or "").strip()
            return "<" + absolute(base, text) + ">" if op == "IRI" else text
        if op == "AnonymousIndividual":
            node = e.get("nodeID")
            return node if node.startswith("_:") else "_:" + node
        if op == "Literal":
            return literal(e)
        if op == "FacetRestriction":
            raise Unsupported("misplaced facet restriction")
        args = []
        if op in CARDINALITY:
            args.append(e.get("cardinality"))
        if op == "HasKey":
            c, *props = list(e)
            objects = [term(x) for x in props if local(x.tag) in ("ObjectProperty", "ObjectInverseOf")]
            data = [term(x) for x in props if local(x.tag) == "DataProperty"]
            if len(objects) + len(data) != len(props):
                raise Unsupported("HasKey content")
            return (op, [term(c), ("", objects), ("", data)])
        for child in e:
            if local(child.tag) == "FacetRestriction":
                args.append("<" + child.get("facet") + ">")
                args.append(term(child[0]))
            else:
                args.append(term(child, op == "Declaration"))
        return (op, args)

    entries = []
    for key in ("ontologyIRI", "versionIRI"):
        if root.get(key):
            entries.append("<" + absolute(base, root.get(key)) + ">")
    for e in root:
        op = local(e.tag)
        if op == "Prefix":
            continue
        if op == "Import":
            entries.append(("Import", ["<" + absolute(base, (e.text or "").strip()) + ">"]))
        else:
            entries.append(term(e))
    return prefix, entries


def write(parsed):
    """The parse tree of functional.parse as OWL/XML, with every name in full."""
    prefix, entries = parsed
    ET.register_namespace("", NS)

    def full(token):
        if token.startswith("<"):
            return token[1:-1]
        p, _, rest = token.partition(":")
        return prefix[p + ":"] + rest

    def lit(parent, token):
        m = re.fullmatch(r'"(.*)"(?:@([\w-]+)|\^\^(.+))?', token, re.S)
        e = ET.SubElement(parent, "{%s}Literal" % NS)
        e.text = re.sub(r"\\(.)", r"\1", m[1], flags=re.S)
        if m[2]:
            e.set("{%s}lang" % XMLNS, m[2])
        if m[3]:
            e.set("datatypeIRI", full(m[3]))
        return e

    def add(parent, x, kind):
        """KIND is the element name a bare name stands for in this position."""
        if isinstance(x, str):
            if x.startswith('"'):
                return lit(parent, x)
            if x.startswith("_:"):
                return ET.SubElement(parent, "{%s}AnonymousIndividual" % NS, nodeID=x[2:])
            if kind == "IRI" or (kind == "Literal" and not x.startswith('"')):
                e = ET.SubElement(parent, "{%s}IRI" % NS)
                e.text = full(x)
                return e
            return ET.SubElement(parent, "{%s}%s" % (NS, kind), IRI=full(x))
        op, args = x
        e = ET.SubElement(parent, "{%s}%s" % (NS, op))
        kinds = KINDS.get(op, lambda n: ["Class"] * n)(len(args))
        if op in CARDINALITY:
            e.set("cardinality", args[0])
            args, kinds = args[1:], kinds[1:]
        if op == "DatatypeRestriction":
            add(e, args[0], "Datatype")
            for f, v in zip(args[1::2], args[2::2]):
                lit(ET.SubElement(e, "{%s}FacetRestriction" % NS, facet=full(f)), v)
            return e
        if op == "HasKey":
            add(e, args[0], "Class")
            for r in args[1][1]:
                add(e, r, "ObjectProperty")
            for r in args[2][1]:
                add(e, r, "DataProperty")
            return e
        if op == "Declaration":
            for a in args:
                if a[0] == "Annotation":
                    add(e, a, "")
                else:
                    ET.SubElement(e, "{%s}%s" % (NS, a[0]), IRI=full(a[1][0]))
            return e
        plain = iter(kinds)
        for a in args:
            add(e, a, "" if isinstance(a, tuple) and a[0] == "Annotation" else next(plain, kinds[-1] if kinds else "Class"))
        return e

    root = ET.Element("{%s}Ontology" % NS)
    body = list(entries)
    for key in ("ontologyIRI", "versionIRI"):
        if body and isinstance(body[0], str):
            root.set(key, full(body.pop(0)))
    for p, v in prefix.items():
        ET.SubElement(root, "{%s}Prefix" % NS, name=p[:-1], IRI=v)
    for x in body:
        if isinstance(x, tuple) and x[0] == "Import":
            ET.SubElement(root, "{%s}Import" % NS).text = full(x[1][0])
        else:
            add(root, x, "Class")
    return ET.tostring(root, encoding="unicode")


def kinds(*pattern, rest=None):
    def f(n):
        out = list(pattern[:n])
        return out + [rest or pattern[-1]] * (n - len(out))
    return f


C, OP, DP, AP, I, D, L, N = ("Class", "ObjectProperty", "DataProperty", "AnnotationProperty",
                             "NamedIndividual", "Datatype", "Literal", "Count")
KINDS = {
    "ObjectInverseOf": kinds(OP),
    "ObjectPropertyChain": kinds(OP),
    "ObjectOneOf": kinds(I),
    "ObjectHasValue": kinds(OP, I),
    "ObjectHasSelf": kinds(OP),
    "ObjectSomeValuesFrom": kinds(OP, C), "ObjectAllValuesFrom": kinds(OP, C),
    "ObjectMinCardinality": kinds(N, OP, C), "ObjectMaxCardinality": kinds(N, OP, C),
    "ObjectExactCardinality": kinds(N, OP, C),
    "DataSomeValuesFrom": kinds(DP, D), "DataAllValuesFrom": kinds(DP, D),
    "DataHasValue": kinds(DP, L),
    "DataMinCardinality": kinds(N, DP, D), "DataMaxCardinality": kinds(N, DP, D),
    "DataExactCardinality": kinds(N, DP, D),
    "DataComplementOf": kinds(D), "DataUnionOf": kinds(D), "DataIntersectionOf": kinds(D),
    "DataOneOf": kinds(L),
    "ClassAssertion": kinds(C, I),
    "ObjectPropertyAssertion": kinds(OP, I, I), "NegativeObjectPropertyAssertion": kinds(OP, I, I),
    "DataPropertyAssertion": kinds(DP, I, L), "NegativeDataPropertyAssertion": kinds(DP, I, L),
    "SameIndividual": kinds(I), "DifferentIndividuals": kinds(I),
    "SubObjectPropertyOf": kinds(OP), "EquivalentObjectProperties": kinds(OP),
    "DisjointObjectProperties": kinds(OP), "InverseObjectProperties": kinds(OP),
    "ObjectPropertyDomain": kinds(OP, C), "ObjectPropertyRange": kinds(OP, C),
    "FunctionalObjectProperty": kinds(OP), "InverseFunctionalObjectProperty": kinds(OP),
    "ReflexiveObjectProperty": kinds(OP), "IrreflexiveObjectProperty": kinds(OP),
    "SymmetricObjectProperty": kinds(OP), "AsymmetricObjectProperty": kinds(OP),
    "TransitiveObjectProperty": kinds(OP),
    "SubDataPropertyOf": kinds(DP), "EquivalentDataProperties": kinds(DP),
    "DisjointDataProperties": kinds(DP), "DataPropertyDomain": kinds(DP, C),
    "DataPropertyRange": kinds(DP, D), "FunctionalDataProperty": kinds(DP),
    "DatatypeDefinition": kinds(D, D),
    "AnnotationAssertion": kinds(AP, "IRI", L),
    "Annotation": kinds(AP, L),
    "SubAnnotationPropertyOf": kinds(AP), "AnnotationPropertyDomain": kinds(AP, "IRI"),
    "AnnotationPropertyRange": kinds(AP, "IRI"),
}

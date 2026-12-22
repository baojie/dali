"""OWL literals, data ranges and typing axioms, shared by both readers.

A data range is a concept over the atoms of Dali/Data.lean. Data values are elements of the
domain like individuals, so a KB that uses them also needs axioms that keep the two apart."""
from fractions import Fraction
import math
import re
import struct

from rdfxml import OWL, RDF, RDFS, XSD, Unsupported

TOP = ["top"]
ANY = ["data", "any"]
OBJECT = ["neg", ANY]
INTEGERS = {"integer": (None, None), "nonNegativeInteger": (0, None), "positiveInteger": (1, None),
            "nonPositiveInteger": (None, 0), "negativeInteger": (None, -1)}
for _name, _bits in (("byte", 8), ("short", 16), ("int", 32), ("long", 64)):
    INTEGERS[_name] = (-2 ** (_bits - 1), 2 ** (_bits - 1) - 1)
    INTEGERS["unsigned" + _name.capitalize()] = (0, 2 ** _bits - 1)
FLOATS = {"float": (">f", ">I", 0x7F800000), "double": (">d", ">Q", 0x7FF0000000000000)}
FACETS = ("minInclusive", "maxInclusive", "minExclusive", "maxExclusive")


def fold(op, cs):
    acc = cs[-1]
    for c in reversed(cs[:-1]):
        acc = [op, c, acc]
    return acc


def short(iri):
    for ns, prefix in ((XSD, "xsd:"), (OWL, "owl:"), (RDF, "rdf:"), (RDFS, "rdfs:")):
        if iri.startswith(ns):
            return prefix + iri[len(ns):]
    return iri


def rank(sort, x):
    """The position of a float in its order. -0 comes just before +0, which is 0."""
    fmt, bits, _ = FLOATS[sort]
    try:
        n = struct.unpack(bits, struct.pack(fmt, x))[0]
    except OverflowError:
        n = FLOATS[sort][2] | (x < 0) << (31 if sort == "float" else 63)
    sign = 1 << (31 if sort == "float" else 63)
    return -(n - sign) - 1 if n & sign else n


def literal(text, datatype="", lang=""):
    """The value of a literal, as JSON for the Lean worker."""
    name = short(datatype)
    kind = name.removeprefix("xsd:")
    ill = Unsupported("ill-typed literal " + name)
    if lang or name in ("", "xsd:string"):
        return ["text", text, lang.lower()]
    if name == "rdf:PlainLiteral":
        body, sep, tag = text.rpartition("@")
        if not sep:
            raise ill
        return ["text", body, tag.lower()]
    text = text.strip()
    if kind in INTEGERS:
        lo, hi = INTEGERS[kind]
        if not re.fullmatch(r"[+-]?[0-9]+", text):
            raise ill
        n = int(text)
        if lo is not None and n < lo or hi is not None and n > hi:
            raise ill
        return ["num", n, 1]
    if kind == "decimal" and re.fullmatch(r"[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)", text):
        q = Fraction(text)
        return ["num", q.numerator, q.denominator]
    if name == "owl:rational" and re.fullmatch(r"[+-]?[0-9]+\s*/\s*[0-9]*[1-9][0-9]*", text):
        a, b = text.split("/")
        q = Fraction(int(a), int(b))
        return ["num", q.numerator, q.denominator]
    if kind == "boolean" and text in ("true", "false", "0", "1"):
        return ["disc", "boolean", int(text in ("true", "1"))]
    if kind in FLOATS:
        if text == "NaN":
            return ["disc", kind + " NaN", 0]
        if text in ("INF", "-INF"):
            return ["disc", kind, rank(kind, math.inf if text == "INF" else -math.inf)]
        if re.fullmatch(r"[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?", text):
            return ["disc", kind, rank(kind, float(text))]
    if name in ("xsd:decimal", "owl:rational", "xsd:boolean", "xsd:float", "xsd:double"):
        raise ill
    raise Unsupported("datatype " + name)


def cardinality(text, datatype="", lang=""):
    """A cardinality: a whole number of any numeric type, or untyped digits."""
    v = literal(text, datatype or XSD + "integer", lang)
    if v[0] != "num" or v[2] != 1 or v[1] < 0:
        raise Unsupported("cardinality literal")
    return v[1]


def value(v):
    return ["data", "value", v]


def bound(op, strict, q):
    return ["data", op, strict, q.numerator, q.denominator]


def datatype(iri):
    name = short(iri)
    kind = name.removeprefix("xsd:")
    simple = {"rdfs:Literal": "any", "xsd:string": "plain", "rdf:PlainLiteral": "text",
              "xsd:decimal": "dec", "owl:rational": "num"}
    if name in simple:
        return ["data", simple[name]]
    if name.startswith("xsd:") and kind in INTEGERS:
        lo, hi = INTEGERS[kind]
        return fold("and", [["data", "int"]]
                    + ([] if lo is None else [bound("ge", False, Fraction(lo))])
                    + ([] if hi is None else [bound("le", False, Fraction(hi))]))
    if name == "owl:real":  # irrational numbers have no literals, so only their number matters
        return ["or", ["data", "num"], ["data", "sort", "irrational"]]
    if name == "xsd:boolean":
        return fold("and", [["data", "sort", kind], ["data", "dge", kind, 0], ["data", "dle", kind, 1]])
    if name.startswith("xsd:") and kind in FLOATS:
        top = rank(kind, math.inf)
        return ["or", fold("and", [["data", "sort", kind], ["data", "dge", kind, -top - 1],
                                   ["data", "dle", kind, top]]), value(["disc", kind + " NaN", 0])]
    raise Unsupported("datatype " + name)


def restriction(base, facets):
    """A datatype with facets, given as (facet IRI, literal value) pairs."""
    kind = short(base).removeprefix("xsd:")
    out = [datatype(base)]
    for facet, v in facets:
        name = short(facet).removeprefix("xsd:")
        if name not in FACETS:
            raise Unsupported("facet " + short(facet))
        op, strict = ("ge" if name.startswith("min") else "le"), name.endswith("Exclusive")
        if kind in FLOATS and v[0] == "disc" and v[1] == kind:
            k = v[2]
            if k in (-1, 0):  # the two zeros are equal in the order
                k = (0 if strict else -1) if op == "ge" else (-1 if strict else 0)
            k += strict * (1 if op == "ge" else -1)
            out.append(["data", "d" + op, kind, k])
        elif (kind in INTEGERS or kind in ("decimal", "owl:rational")) and v[0] == "num":
            out.append(bound(op, strict, Fraction(v[1], v[2])))
        else:
            raise Unsupported("facet value for " + short(base))
    return fold("and", out)


def complement(c):
    return ["and", ANY, ["neg", c]]


def on_data(c):
    """The truth value of an object-level concept at a data value, or None if it depends on it.
    Classes, individuals and property assertions are false there."""
    op, args = c[0], c[1:]
    if op in ("top", "all", "max"):
        return True
    if op in ("bot", "atom", "nom", "self", "ex"):
        return False
    if op == "min":
        return args[0] == 0
    if op == "data":
        return True if args == ["any"] else None
    vals = [on_data(a) for a in args]
    if op == "neg":
        return None if vals[0] is None else not vals[0]
    stop = op == "or"
    return stop if stop in vals else (None if None in vals else not stop)


def names(x, individuals, roles, found):
    op = x[0]
    if op == "nom":
        individuals.add(x[1])
    elif op == "data":
        found.add("data")
    elif op in ("ex", "all", "self"):
        roles.add(x[1])
    elif op in ("min", "max", "incl", "inv", "trans", "disj"):
        roles.update(r for r in x[1:] if isinstance(r, str))
    elif op == "chain":
        roles.update(x[1] + [x[2]])
    for y in x[1:]:
        if op not in ("data", "chain") and isinstance(y, list):
            names(y, individuals, roles, found)


def separate(axioms, goals, data_roles):
    """Keep individuals and data values apart. KBs without data are returned unchanged.

    Every role gets a range, every individual is an object, and an object exists. An axiom C ⊑ D
    that would say something about data values is restricted to objects. A goal C ⊑ D always is:
    classes may hold at data values in a model, which must not count as a counterexample. For the
    same reason roles get a domain if a goal is about roles."""
    individuals, roles, found = set(), set(), set()
    for x in axioms + goals:
        names(x, individuals, roles, found)
    if not found and not data_roles:
        return axioms, goals

    def restrict(x, goal=False):
        if x[0] != "sub" or x[1][0] == "nom":
            return x
        if not goal and (on_data(x[1]) is False or on_data(x[2]) is True):
            return x
        return ["sub", OBJECT if x[1] == TOP else ["and", x[1], OBJECT], x[2]]

    typing = [["sub", TOP, ["all", r, ANY if r in data_roles else OBJECT]] for r in sorted(roles)]
    typing += [["sub", ["nom", a], OBJECT] for a in sorted(individuals) or ["some object"]]
    if any(x[0] != "sub" for x in goals):
        typing += [["sub", ["ex", r, TOP], OBJECT] for r in sorted(roles)]
    return [restrict(x) for x in axioms] + typing, [restrict(x, True) for x in goals]

"""OWL literals, data ranges and typing axioms, shared by both readers.

A data range is a concept over the atoms of Dali/Data.lean. Data values are elements of the
domain like individuals, so a KB that uses them also needs axioms that keep the two apart."""
import base64
import binascii
from datetime import date
from fractions import Fraction
import math
import re
import struct
import xml.etree.ElementTree as ET

from rdfxml import OWL, RDF, RDFS, XSD, Unsupported
import xsdregex as rx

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
LENGTHS = ("length", "minLength", "maxLength")
# The string datatypes of OWL 2: their value spaces as patterns, and their whiteSpace facets
_NOSPACE = ("cls", rx.minus(rx.XMLCHAR, rx.SPACE))
STRINGS = {
    "string": (rx.any_char(), None),
    "normalizedString": (("rep", ("cls", rx.minus(rx.XMLCHAR, [(9, 10), (13, 13)])), 0, None), "replace"),
    "token": (("rep", ("seq", [("rep", _NOSPACE, 1, None),
                               ("rep", ("seq", [rx.literal(" "), ("rep", _NOSPACE, 1, None)]), 0, None)]),
               0, 1), "collapse"),
    "language": (rx.parse("[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*"), "collapse"),
    "NMTOKEN": (rx.parse("\\c+"), "collapse"),
    "Name": (rx.parse("\\i\\c*"), "collapse"),
    "NCName": (rx.parse("[\\i-[:]][\\c-[:]]*"), "collapse"),
}
# Binary values and URIs: a sort each, of disjoint value spaces (OWL 2 datatype map, section 4.5-4.6)
BINARY = ("hexBinary", "base64Binary")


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


def instant(text):
    """xsd:dateTime as (seconds, time zone in minutes or None). Without a zone, UTC is assumed."""
    m = re.fullmatch(r"(\d{4})-(\d\d)-(\d\d)T(\d\d):(\d\d):(\d\d(?:\.\d+)?)(Z|[+-]\d\d:\d\d)?", text, re.ASCII)
    if not m:
        raise ValueError(text)
    hour, minute, second = int(m[4]), int(m[5]), Fraction(m[6])
    if minute > 59 or second >= 60 or hour > 24 or hour == 24 and (minute or second):
        raise ValueError(text)
    zone = None
    if m[7]:
        h, mm = (0, 0) if m[7] == "Z" else (int(m[7][1:3]), int(m[7][4:]))
        if mm > 59 or h * 60 + mm > 840:
            raise ValueError(text)
        zone = (h * 60 + mm) * (-1 if m[7][0] == "-" else 1)
    day = date(int(m[1]), int(m[2]), int(m[3])).toordinal()
    return day * 86400 + hour * 3600 + (minute - (zone or 0)) * 60 + second, zone


def xml_value(text):
    """XML literals are equal if their canonical forms are. The form is encoded as one number,
    so that XML literals are an unordered infinite sort of their own."""
    try:
        form = ET.canonicalize("<r>" + text + "</r>")
    except ET.ParseError:
        raise Unsupported("ill-typed literal rdf:XMLLiteral") from None
    return ["disc", "XMLLiteral", int.from_bytes(form.encode(), "big")]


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
    if name == "rdf:XMLLiteral":
        return xml_value(text)
    if name.startswith("xsd:") and kind in STRINGS:
        tree, mode = STRINGS[kind]
        text = white(text, mode)
        if not rx.matches(tree, text):
            raise ill
        return ["text", text, ""]
    text = text.strip()
    if name.startswith("xsd:") and kind in BINARY:
        try:
            if kind == "hexBinary":
                if not re.fullmatch("([0-9a-fA-F]{2})*", text):
                    raise ill
                data = bytes.fromhex(text)
            else:
                data = base64.b64decode(text.replace(" ", ""), validate=True)
        except binascii.Error:
            raise ill from None
        return ["disc", kind, code(data)]
    if name == "xsd:anyURI":
        return ["disc", kind, code(re.sub(r"[\t\n\r ]+", " ", text).strip(" ").encode())]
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
    if name in ("xsd:dateTime", "xsd:dateTimeStamp"):
        try:
            q, zone = instant(text)
        except ValueError:
            raise ill from None
        if zone is None and name == "xsd:dateTimeStamp":
            raise ill
        return ["time", q.numerator, q.denominator, zone]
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


def pat(tree, on_lang=False):
    return ["data", "pat", on_lang, rx.encode(tree)]


def octets(n):
    """The code of the first sequence of n octets: sequences are numbered by length, then in order"""
    return (256 ** n - 1) // 255


def code(data):
    return octets(len(data)) + int.from_bytes(data, "big")


def white(text, mode):
    if mode == "replace":
        return re.sub(r"[\t\n\r]", " ", text)
    if mode == "collapse":
        return re.sub(r"[\t\n\r ]+", " ", text).strip(" ")
    return text


def lang_range(text):
    """Basic filtering (RFC 4647, section 3.3.1) on the lower-case tags of the values"""
    if text == "*":
        return ("rep", ("cls", rx.XMLCHAR), 1, None)
    return ("seq", [rx.literal(text.lower()),
                    ("rep", ("seq", [rx.literal("-"), rx.any_char()]), 0, 1)])


def bound(op, strict, q):
    return ["data", op, strict, q.numerator, q.denominator]


def datatype(iri):
    name = short(iri)
    kind = name.removeprefix("xsd:")
    simple = {"rdfs:Literal": "any", "xsd:string": "plain", "rdf:PlainLiteral": "text",
              "xsd:decimal": "dec", "owl:rational": "num", "xsd:dateTime": "time"}
    if name in simple:
        return ["data", simple[name]]
    if name.startswith("xsd:") and kind in INTEGERS:
        lo, hi = INTEGERS[kind]
        return fold("and", [["data", "int"]]
                    + ([] if lo is None else [bound("ge", False, Fraction(lo))])
                    + ([] if hi is None else [bound("le", False, Fraction(hi))]))
    if name == "owl:real":  # irrational numbers have no literals, so only their number matters
        return ["or", ["data", "num"], ["data", "sort", "irrational"]]
    if name == "xsd:dateTimeStamp":
        return ["and", ["data", "time"], ["data", "zoned"]]
    if name == "rdf:XMLLiteral":
        return ["data", "sort", "XMLLiteral"]
    if name.startswith("xsd:") and kind in STRINGS:
        return ["and", ["data", "plain"], pat(STRINGS[kind][0])]
    if name.startswith("xsd:") and (kind in BINARY or kind == "anyURI"):
        return ["and", ["data", "sort", kind], ["data", "dge", kind, 0]]
    if name == "xsd:boolean":
        return fold("and", [["data", "sort", kind], ["data", "dge", kind, 0], ["data", "dle", kind, 1]])
    if name.startswith("xsd:") and kind in FLOATS:
        top = rank(kind, math.inf)
        return ["or", fold("and", [["data", "sort", kind], ["data", "dge", kind, -top - 1],
                                   ["data", "dle", kind, top]]), value(["disc", kind + " NaN", 0])]
    raise Unsupported("datatype " + name)


def time_bound(op, strict, v):
    """Compare instants. If only one side has a time zone, the order must hold for every zone the
    other could have, up to 14 hours either way."""
    q, zone = Fraction(v[1], v[2]), v[3]
    far = q + (1 if op == "ge" else -1) * 14 * 3600
    same, other = (["data", "t" + op, strict, x.numerator, x.denominator] for x in (q, far))
    zoned = ["data", "zoned"]
    mine, theirs = (zoned, ["neg", zoned]) if zone is not None else (["neg", zoned], zoned)
    return ["or", ["and", mine, same], ["and", theirs, other]]


def restriction(base, facets, base_range=None):
    """A datatype with facets, given as (facet IRI, literal value) pairs. BASE names the built-in
    datatype the facets apply to; BASE_RANGE, if given, is the data range to restrict, a restriction
    of BASE itself."""
    kind = short(base).removeprefix("xsd:")
    text = short(base) == "rdf:PlainLiteral" or short(base).startswith("xsd:") and kind in STRINGS
    out = [base_range or datatype(base)]
    for facet, v in facets:
        name = short(facet).removeprefix("xsd:")
        whole = v[0] == "num" and v[2] == 1 and v[1] >= 0
        if name in LENGTHS and whole and (text or kind in BINARY):
            n = v[1]
            lo, hi = {"length": (n, n), "minLength": (n, None), "maxLength": (0, n)}[name]
            if text:
                out.append(pat(rx.any_char(lo, hi)))
            else:
                out.append(["data", "dge", kind, octets(lo)])
                if hi is not None:
                    out.append(["data", "dle", kind, octets(hi + 1) - 1])
            continue
        if name == "pattern" and text and v[0] == "text" and v[2] == "":
            out.append(pat(rx.parse(v[1])))
            continue
        if name == "rdf:langRange" and short(base) == "rdf:PlainLiteral" and v[0] == "text" and v[2] == "":
            out.append(pat(lang_range(v[1]), True))
            continue
        if name not in FACETS:
            raise Unsupported("facet " + short(facet))
        op, strict = ("ge" if name.startswith("min") else "le"), name.endswith("Exclusive")
        if kind in FLOATS and v[0] == "disc" and v[1] == kind:
            k = v[2]
            if k in (-1, 0):  # the two zeros are equal in the order
                k = (0 if strict else -1) if op == "ge" else (-1 if strict else 0)
            k += strict * (1 if op == "ge" else -1)
            out.append(["data", "d" + op, kind, k])
        elif kind in ("dateTime", "dateTimeStamp") and v[0] == "time":
            out.append(time_bound(op, strict, v))
        elif kind == "owl:real" and v[0] == "num":
            # Endpoints are rational. Split the irrational sort jointly
            # for premises and conclusions once all endpoints are known.
            q = Fraction(v[1], v[2])
            out.append(["or", bound(op, strict, q), ["data", "irr", op, q.numerator, q.denominator]])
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
        if x[1] == "irr":
            found.add(Fraction(x[3], x[4]))
    elif op in ("ex", "all", "self"):
        roles.add(x[1])
    elif op in ("min", "max", "incl", "inv", "trans", "disj"):
        roles.update(r for r in x[1:] if isinstance(r, str))
    elif op == "chain":
        roles.update(x[1] + [x[2]])
    for y in x[1:]:
        if op not in ("data", "chain") and isinstance(y, list):
            names(y, individuals, roles, found)


def split_irrationals(axioms, goals, endpoints):
    """Each open interval between successive cuts, including the two
    unbounded tails, contains infinitely many irrationals. A distinct
    infinite sort per interval preserves every finite choice of witnesses.
    No literal denotes an irrational or tests its order inside a cell.
    """
    indices = {q: i for i, q in enumerate(sorted(endpoints))}
    cells = [["data", "sort", "irrational " + str(i)] for i in range(len(indices) + 1)]

    def union(xs):
        if len(xs) == 1:
            return xs[0]
        mid = len(xs) // 2
        return ["or", union(xs[:mid]), union(xs[mid:])]

    whole = union(cells)

    def lower(x):
        if not isinstance(x, list) or not x:
            return x
        if x == ["data", "sort", "irrational"]:
            return whole
        if x[:2] == ["data", "irr"]:
            cut = indices[Fraction(x[3], x[4])] + 1
            return union(cells[cut:] if x[2] == "ge" else cells[:cut])
        if x[0] in ("data", "chain"):
            return x
        return [lower(y) for y in x]

    return list(map(lower, axioms)), list(map(lower, goals))


def separate(axioms, goals, data_roles):
    """Keep individuals and data values apart. KBs without data are returned unchanged.

    Every role gets a range, every individual is an object, and an object exists. An axiom C ⊑ D
    that would say something about data values is restricted to objects. A goal C ⊑ D always is:
    classes may hold at data values in a model, which must not count as a counterexample. For the
    same reason roles get a domain if a goal is about roles."""
    individuals, roles, found = set(), set(), set()
    for x in axioms + goals:
        names(x, individuals, roles, found)
    if cuts := found - {"data"}:
        axioms, goals = split_irrationals(axioms, goals, cuts)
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
    # Classes contain only objects. Said for the names defined by C ⊑ A and A ⊑ C, it lets the
    # reasoner see the restricted pair as the definition A ≡ C ⊓ OBJECT
    restricted = [restrict(x) for x in axioms]
    heads = {tuple(x[2]) for x, y in zip(axioms, restricted) if x != y and x[2][0] == "atom"}
    subjects = {tuple(x[1]) for x in axioms if x[0] == "sub" and x[1][0] == "atom"}
    typing += [["sub", list(a), OBJECT] for a in sorted(heads & subjects)]
    return restricted + typing, [restrict(x, True) for x in goals]

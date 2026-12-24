"""OWL 2 Manchester Syntax, read into and written from the parse tree of functional.parse.

The reader also takes the OWL API's extensions: a class expression after Class: (a general
class inclusion) and an inverse property after ObjectProperty:."""
import re

import functional
from rdfxml import OWL, RDF, RDFS, XSD, Unsupported

TOKEN = re.compile(r'''
    (?P<ws>\s+|//[^\n]*)
  | (?P<iri><[^<>"{}|^`\\\s]*>)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<dt>\^\^)
  | (?P<lang>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)
  | (?P<cmp><=|>=|<|>)
  | (?P<punct>[(){}\[\],])
  | (?P<word>[^\s(){}\[\],"<>^@]+)
''', re.X)
FRAMES = {"Class", "ObjectProperty", "DataProperty", "AnnotationProperty", "Individual", "Datatype",
          "EquivalentClasses", "DisjointClasses", "EquivalentProperties", "DisjointProperties",
          "SameIndividual", "DifferentIndividuals", "Rule", "Prefix", "Ontology", "Import",
          "Annotations"}
SECTIONS = {"Annotations", "SubClassOf", "EquivalentTo", "DisjointWith", "DisjointUnionOf", "HasKey",
            "Domain", "Range", "Characteristics", "SubPropertyOf", "InverseOf", "SubPropertyChain",
            "Types", "Facts", "SameAs", "DifferentFrom"}
KEYWORDS = {k + ":" for k in FRAMES | SECTIONS}
RESTRICT = {"some", "only", "value", "Self", "min", "max", "exactly"}
FACETS = {"<=": "maxInclusive", "<": "maxExclusive", ">=": "minInclusive",
          ">": "minExclusive", "length": "length", "minLength": "minLength",
          "maxLength": "maxLength", "pattern": "pattern", "totalDigits": "totalDigits",
          "fractionDigits": "fractionDigits"}
CHARACTERISTICS = {"Functional", "InverseFunctional", "Reflexive", "Irreflexive", "Symmetric",
                   "Asymmetric", "Transitive"}
DATATYPES = {RDFS + "Literal", RDF + "PlainLiteral", RDF + "XMLLiteral", RDF + "langString",
             OWL + "real", OWL + "rational"}


def tokens(src):
    out, end = [], 0
    for m in TOKEN.finditer(src):
        if m.start() != end:
            break
        end = m.end()
        if m.lastgroup == "ws":
            continue
        kind, text = m.lastgroup, m.group()
        if kind == "word" and text in KEYWORDS:
            kind = "key"
        out.append((kind, text))
    if end != len(src):
        raise Unsupported(f"Manchester syntax token at line {src.count(chr(10), 0, end) + 1}")
    out.append(("eof", ""))
    return out


def read(source):
    """Return (prefixes, entries) as functional.parse does."""
    if isinstance(source, bytes):
        source = source.decode("utf-8")
    toks = tokens(source)
    pos = 0
    prefix = functional.BUILTINS.copy()
    header, entries = [], []
    kinds = {}  # full IRI -> entity kind, from the frames

    def full(token):
        if token.startswith("<"):
            return token[1:-1]
        p, sep, local = token.partition(":")
        if not sep:
            p, local = "", token
        return prefix.get(p + ":", "") + local if p + ":" in prefix else None

    # Entity kinds first, since "p some X" depends on whether p is a data property.
    for i, (k, t) in enumerate(toks):
        if k == "key" and t == "Prefix:" and toks[i + 1][0] == "word" and toks[i + 2][0] == "iri":
            prefix[toks[i + 1][1]] = toks[i + 2][1][1:-1]
    for i, (k, t) in enumerate(toks):
        if k == "key" and t[:-1] in ENTITY_FRAMES and toks[i + 1][0] in ("word", "iri"):
            name = full(toks[i + 1][1])
            if name:
                kinds.setdefault(name, t[:-1])

    def peek(n=0):
        return toks[pos + n]

    def take(kind=None, text=None):
        nonlocal pos
        k, t = toks[pos]
        if (kind and k != kind) or (text is not None and t != text):
            raise Unsupported(f"Manchester syntax: expected {text or kind}, got {t or k}")
        pos += 1
        return t

    def at(text):
        return peek()[1] == text and peek()[0] in ("word", "punct", "key", "cmp")

    def name():
        k, t = peek()
        if k == "iri":
            take()
            return t
        if k != "word" or t in ("and", "or", "not", "that", "inverse") or t in RESTRICT:
            raise Unsupported("Manchester syntax: expected a name, got " + (t or k))
        take()
        if t.startswith("_:"):
            return t
        p, sep, local = t.partition(":")
        if not sep:
            if ":" not in prefix:
                raise Unsupported("Manchester syntax: no default prefix for " + t)
            return ":" + t
        if p + ":" not in prefix:
            raise Unsupported("Manchester syntax prefix " + p)
        return t

    def kind_of(token):
        if isinstance(token, tuple) or token.startswith("_:"):
            return None
        return kinds.get(full(token))

    def literal():
        k, t = peek()
        if k == "str":
            take()
            if peek()[0] == "dt":
                take()
                return t + "^^" + name()
            if peek()[0] == "lang":
                return t + take()
            return t
        if k == "word":
            m = re.fullmatch(r"([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?|[+-]?INF(?=[fF])|NaN(?=[fF]))([fF]?)", t)
            if m:
                take()
                text = m[1]
                if m[2]:
                    dt = "float"
                elif re.search(r"[.eE]", text):
                    dt = "decimal" if not re.search(r"[eE]", text) else "double"
                else:
                    dt = "integer"
                return '"' + text + '"^^xsd:' + dt
            if t in ("true", "false"):
                take()
                return '"' + t + '"^^xsd:boolean'
        raise Unsupported("Manchester syntax: expected a literal, got " + (t or k))

    def literal_next():
        k, t = peek()
        return k == "str" or (k == "word" and (t in ("true", "false") or re.fullmatch(r"[+-]?(?:[\d.].*|INF[fF])|NaN[fF]", t)))

    def object_property():
        if at("inverse"):
            take()
            if at("("):
                take()
                r = object_property()
                take("punct", ")")
            else:
                r = object_property()
            return ("ObjectInverseOf", [r])
        return name()

    def is_data(r):
        if isinstance(r, tuple):
            return False
        return kind_of(r) == "DataProperty"

    def data_range():
        parts = [data_conjunction()]
        while at("or"):
            take()
            parts.append(data_conjunction())
        return parts[0] if len(parts) == 1 else ("DataUnionOf", parts)

    def data_conjunction():
        parts = [data_primary()]
        while at("and"):
            take()
            parts.append(data_primary())
        return parts[0] if len(parts) == 1 else ("DataIntersectionOf", parts)

    def data_primary():
        if at("not"):
            take()
            return ("DataComplementOf", [data_primary()])
        if at("{"):
            take()
            values = [literal()]
            while at(","):
                take()
                values.append(literal())
            take("punct", "}")
            return ("DataOneOf", values)
        if at("("):
            take()
            d = data_range()
            take("punct", ")")
            return d
        d = name()
        if at("["):
            take()
            facets = []
            while True:
                f = take()
                if f not in FACETS:
                    raise Unsupported("Manchester facet " + f)
                facets += ["xsd:" + FACETS[f], literal()]
                if not at(","):
                    break
                take()
            take("punct", "]")
            return ("DatatypeRestriction", [d] + facets)
        return d

    def looks_like_data(token_index):
        k, t = toks[token_index]
        if k in ("str",) or t in ("{",) and toks[token_index + 1][0] == "str":
            return True
        if k in ("word", "iri"):
            n = full(t) if not t.startswith("_:") else None
            return n is not None and (n.startswith(XSD) or n in DATATYPES or kinds.get(n) == "Datatype")
        return False

    def restriction(r):
        op = take()
        data = is_data(r) or (kind_of(r) is None and not isinstance(r, tuple) and (
            (op == "value" and literal_next()) or (op in ("some", "only") and looks_like_data(pos))
            or (op in ("min", "max", "exactly") and looks_like_data(pos + 1))))
        if op == "Self":
            return ("ObjectHasSelf", [r])
        if op == "value":
            return ("DataHasValue", [r, literal()]) if data else ("ObjectHasValue", [r, name()])
        if op in ("some", "only"):
            kind = ("Data" if data else "Object") + ("SomeValuesFrom" if op == "some" else "AllValuesFrom")
            return (kind, [r, data_primary() if data else primary()])
        n = take("word")
        if not n.isdecimal():
            raise Unsupported("Manchester cardinality " + n)
        kind = ("Data" if data else "Object") + {"min": "Min", "max": "Max", "exactly": "Exact"}[op] + "Cardinality"
        args = [n, r]
        k, t = peek()
        if k in ("iri", "str") or (k == "punct" and t in "({") or (
                k == "word" and t not in ("and", "or", "that", "o") and t not in RESTRICT):
            args.append(data_primary() if data else primary())
        return (kind, args)

    def description():
        parts = [conjunction()]
        while at("or"):
            take()
            parts.append(conjunction())
        return parts[0] if len(parts) == 1 else ("ObjectUnionOf", parts)

    def conjunction():
        parts = [primary()]
        while at("and") or at("that"):
            take()
            parts.append(primary())
        return parts[0] if len(parts) == 1 else ("ObjectIntersectionOf", parts)

    def primary():
        if at("not"):
            take()
            return ("ObjectComplementOf", [primary()])
        if at("{"):
            take()
            items = [name()]
            while at(","):
                take()
                items.append(name())
            take("punct", "}")
            return ("ObjectOneOf", items)
        if at("("):
            take()
            c = description()
            take("punct", ")")
            return c
        if at("inverse"):
            return restriction(object_property())
        k, t = peek(1)
        if k == "word" and t in RESTRICT:
            return restriction(name())
        return name()

    def listing(item):
        """An annotated list: items separated by commas, each with optional annotations."""
        out = []
        while True:
            ann = annotations() if at("Annotations:") else []
            out.append((ann, item()))
            if not at(","):
                return out
            take()

    def annotation():
        p = name()
        k, t = peek()
        value = literal() if literal_next() else name()
        return ("Annotation", [p, value])

    def annotation_list():
        return [("Annotation", ann + a[1]) for ann, a in listing(annotation)]

    def annotations():
        take("key", "Annotations:")
        return annotation_list()

    def emit(op, ann, *args):
        entries.append((op, list(ann) + list(args)))

    def declaration(kind, n):
        if isinstance(n, str) and not n.startswith("_:"):
            entries.append(("Declaration", [(kind, [n])]))

    def class_frame():
        c = description()
        if isinstance(c, str):
            declaration("Class", c)
        while peek()[0] == "key" and peek()[1][:-1] in SECTIONS:
            section = take()[:-1]
            if section == "Annotations":
                for a in annotation_list():
                    emit("AnnotationAssertion", a[1][:-2], a[1][-2], c, a[1][-1])
            elif section == "SubClassOf":
                for ann, d in listing(description):
                    emit("SubClassOf", ann, c, d)
            elif section == "EquivalentTo":
                for ann, d in listing(description):
                    emit("EquivalentClasses", ann, c, d)
            elif section == "DisjointWith":
                for ann, d in listing(description):
                    emit("DisjointClasses", ann, c, d)
            elif section == "DisjointUnionOf":
                ann = annotations() if at("Annotations:") else []
                parts = [description()]
                while at(","):
                    take()
                    parts.append(description())
                emit("DisjointUnion", ann, c, *parts)
            elif section == "HasKey":
                ann = annotations() if at("Annotations:") else []
                props = [object_property()]
                while at(","):
                    take()
                    props.append(object_property())
                objects = [r for r in props if not is_data(r)]
                emit("HasKey", ann, c, ("", objects), ("", [r for r in props if is_data(r)]))
            else:
                raise Unsupported("Manchester class section " + section)

    def property_frame(kind):
        data = kind == "DataProperty"
        r = object_property() if kind == "ObjectProperty" else name()
        declaration(kind, r)
        pre = {"ObjectProperty": "Object", "DataProperty": "Data", "AnnotationProperty": "Annotation"}[kind]
        while peek()[0] == "key" and peek()[1][:-1] in SECTIONS:
            section = take()[:-1]
            if section == "Annotations":
                for a in annotation_list():
                    emit("AnnotationAssertion", a[1][:-2], a[1][-2], r, a[1][-1])
            elif section in ("Domain", "Range") and kind == "AnnotationProperty":
                for ann, d in listing(name):
                    emit("AnnotationProperty" + section, ann, r, d)
            elif section == "Domain":
                for ann, d in listing(description):
                    emit(pre + "PropertyDomain", ann, r, d)
            elif section == "Range":
                for ann, d in listing(data_range if data else description):
                    emit(pre + "PropertyRange", ann, r, d)
            elif section == "Characteristics":
                for ann, ch in listing(lambda: take("word")):
                    if ch not in CHARACTERISTICS or (data and ch != "Functional"):
                        raise Unsupported("Manchester characteristic " + ch)
                    emit(ch + pre + "Property", ann, r)
            elif section == "SubPropertyOf":
                item = name if kind != "ObjectProperty" else object_property
                for ann, s in listing(item):
                    emit("Sub" + pre + "PropertyOf", ann, r, s)
            elif section in ("EquivalentTo", "DisjointWith") and kind != "AnnotationProperty":
                item = name if data else object_property
                op = ("Equivalent" if section == "EquivalentTo" else "Disjoint") + pre + "Properties"
                for ann, s in listing(item):
                    emit(op, ann, r, s)
            elif section == "InverseOf" and kind == "ObjectProperty":
                for ann, s in listing(object_property):
                    emit("InverseObjectProperties", ann, r, s)
            elif section == "SubPropertyChain" and kind == "ObjectProperty":
                ann = annotations() if at("Annotations:") else []
                chain = [object_property()]
                while at("o"):
                    take()
                    chain.append(object_property())
                emit("SubObjectPropertyOf", ann, ("ObjectPropertyChain", chain), r)
            else:
                raise Unsupported("Manchester property section " + section)

    def fact():
        negative = at("not")
        if negative:
            take()
        r = object_property()
        if not isinstance(r, tuple) and (literal_next() or is_data(r)):
            return ("Negative" if negative else "") + "DataPropertyAssertion", r, literal()
        return ("Negative" if negative else "") + "ObjectPropertyAssertion", r, name()

    def individual_frame():
        a = name()
        declaration("NamedIndividual", a)
        while peek()[0] == "key" and peek()[1][:-1] in SECTIONS:
            section = take()[:-1]
            if section == "Annotations":
                for x in annotation_list():
                    emit("AnnotationAssertion", x[1][:-2], x[1][-2], a, x[1][-1])
            elif section == "Types":
                for ann, c in listing(description):
                    emit("ClassAssertion", ann, c, a)
            elif section == "Facts":
                for ann, (op, r, v) in listing(fact):
                    emit(op, ann, r, a, v)
            elif section in ("SameAs", "DifferentFrom"):
                op = "SameIndividual" if section == "SameAs" else "DifferentIndividuals"
                for ann, b in listing(name):
                    emit(op, ann, a, b)
            else:
                raise Unsupported("Manchester individual section " + section)

    def datatype_frame():
        d = name()
        declaration("Datatype", d)
        while peek()[0] == "key" and peek()[1][:-1] in SECTIONS:
            section = take()[:-1]
            if section == "Annotations":
                for x in annotation_list():
                    emit("AnnotationAssertion", x[1][:-2], x[1][-2], d, x[1][-1])
            elif section == "EquivalentTo":
                ann = annotations() if at("Annotations:") else []
                emit("DatatypeDefinition", ann, d, data_range())
            else:
                raise Unsupported("Manchester datatype section " + section)

    def misc(frame):
        ann = annotations() if at("Annotations:") else []
        if frame in ("EquivalentClasses", "DisjointClasses"):
            item = description
        elif frame in ("SameIndividual", "DifferentIndividuals"):
            item = name
        else:
            item = object_property
        xs = [item()]
        while at(","):
            take()
            xs.append(item())
        if frame.endswith("Properties"):
            pre = "Data" if all(is_data(x) for x in xs) else "Object"
            frame = frame.replace("Properties", pre + "Properties")
        emit(frame, ann, *xs)

    while peek()[0] == "key" and peek()[1] == "Prefix:":
        take()
        take("word")
        take("iri")
    if at("Ontology:"):
        take()
        for _ in range(2):
            if peek()[0] == "iri":
                header.append(take())
        while at("Import:") or at("Annotations:"):
            if take() == "Import:":
                header.append(("Import", [take("iri")]))
            else:
                header.extend(annotation_list())
    while peek()[0] != "eof":
        frame = take("key")[:-1]
        if frame == "Class":
            class_frame()
        elif frame in ("ObjectProperty", "DataProperty", "AnnotationProperty"):
            property_frame(frame)
        elif frame == "Individual":
            individual_frame()
        elif frame == "Datatype":
            datatype_frame()
        elif frame in ("EquivalentClasses", "DisjointClasses", "EquivalentProperties",
                       "DisjointProperties", "SameIndividual", "DifferentIndividuals"):
            misc(frame)
        elif frame == "Rule":
            raise Unsupported("SWRL")
        else:
            raise Unsupported("Manchester frame " + frame)
    return prefix, header + entries


ENTITY_FRAMES = {"Class", "ObjectProperty", "DataProperty", "AnnotationProperty", "Individual", "Datatype"}


def write(parsed):
    """The parse tree of functional.parse as Manchester syntax, one frame per axiom and every name
    as a full IRI. A general class inclusion uses the OWL API's form: Class: <expression>."""
    _, entries = functional.expand(parsed)
    data_props, datatypes_ = set(), set()
    facet_names = {XSD + v: k for k, v in FACETS.items()} | {RDF + "langRange": "langRange"}

    def scan(x, role=None):
        if isinstance(x, str):
            return
        op, args = x
        if op.startswith("Data") and op not in ("DataOneOf",) and args and not op.startswith(("DataUnion", "DataIntersection", "DataComplement")):
            for a in args:
                if isinstance(a, str) and a.startswith("<"):
                    data_props.add(a)
                    break
                if isinstance(a, str) and a.isdecimal():
                    continue
                break
        if op in ("SubDataPropertyOf", "EquivalentDataProperties", "DisjointDataProperties",
                  "FunctionalDataProperty", "DataPropertyDomain", "DataPropertyRange"):
            data_props.update(a for a in args if isinstance(a, str) and a.startswith("<"))
        if op == "HasKey":
            data_props.update(args[2][1])
        if op == "Declaration" and args[0][0] == "DataProperty":
            data_props.add(args[0][1][0])
        if op in ("Declaration",) and args[0][0] == "Datatype":
            datatypes_.add(args[0][1][0])
        for a in args:
            scan(a)

    for x in entries:
        scan(x)

    def prop(r):
        if isinstance(r, tuple):
            if r[0] != "ObjectInverseOf":
                raise Unsupported("Manchester property " + r[0])
            return "inverse (" + prop(r[1][0]) + ")"
        return r

    def lit(v):
        if v.startswith('"'):
            return v
        raise Unsupported("Manchester literal " + v)

    def drange(x):
        if isinstance(x, str):
            return x
        op, args = x
        if op == "DataIntersectionOf" or op == "DataUnionOf":
            return "(" + (" and " if op == "DataIntersectionOf" else " or ").join(map(drange, args)) + ")"
        if op == "DataComplementOf":
            return "not (" + drange(args[0]) + ")"
        if op == "DataOneOf":
            return "{" + ", ".join(map(lit, args)) + "}"
        if op == "DatatypeRestriction":
            facets = []
            for f, v in zip(args[1::2], args[2::2]):
                name = facet_names.get(f[1:-1])
                if not name:
                    raise Unsupported("Manchester facet " + f)
                facets.append(name + " " + lit(v))
            return args[0] + "[" + ", ".join(facets) + "]"
        raise Unsupported("Manchester data range " + op)

    def expr(x):
        if isinstance(x, str):
            return x
        op, args = x
        if op in ("ObjectIntersectionOf", "ObjectUnionOf"):
            return "(" + (" and " if op == "ObjectIntersectionOf" else " or ").join(map(expr, args)) + ")"
        if op == "ObjectComplementOf":
            return "not (" + expr(args[0]) + ")"
        if op == "ObjectOneOf":
            return "{" + ", ".join(args) + "}"
        if op in ("ObjectSomeValuesFrom", "ObjectAllValuesFrom"):
            return "(" + prop(args[0]) + (" some " if "Some" in op else " only ") + expr(args[1]) + ")"
        if op == "ObjectHasValue":
            return "(" + prop(args[0]) + " value " + args[1] + ")"
        if op == "ObjectHasSelf":
            return "(" + prop(args[0]) + " Self)"
        if op in ("DataSomeValuesFrom", "DataAllValuesFrom"):
            if len(args) != 2:
                raise Unsupported("Manchester n-ary data restriction")
            return "(" + args[0] + (" some " if "Some" in op else " only ") + drange(args[1]) + ")"
        if op == "DataHasValue":
            return "(" + args[0] + " value " + lit(args[1]) + ")"
        if op.endswith("Cardinality"):
            word = {"Min": "min", "Max": "max", "Exa": "exactly"}[op.removeprefix("Object").removeprefix("Data")[:3]]
            filler = ""
            if len(args) == 3:
                filler = " " + (drange(args[2]) if op.startswith("Data") else expr(args[2]))
            r = args[1] if op.startswith("Data") else prop(args[1])
            return "(" + r + " " + word + " " + args[0] + filler + ")"
        raise Unsupported("Manchester class expression " + op)

    def ann(anns):
        if not anns:
            return ""
        return "Annotations: " + ", ".join(map(ann_item, anns)) + " "

    def ann_item(a):
        inner = [x for x in a[1] if isinstance(x, tuple)]
        p, v = [x for x in a[1] if not isinstance(x, tuple)]
        return ann(inner) + p + " " + v

    out, header = [], ["Ontology:"]
    for k in data_props:
        out.append("DataProperty: " + k)
    for k in datatypes_:
        out.append("Datatype: " + k)
    body = list(entries)
    for _ in range(2):
        if body and isinstance(body[0], str):
            header.append(body.pop(0))
    for x in body:
        op, args = x
        anns = [a for a in args if isinstance(a, tuple) and a[0] == "Annotation"]
        args = [a for a in args if not (isinstance(a, tuple) and a[0] == "Annotation")]
        a = ann(anns)
        if op == "Import":
            header.append("Import: " + args[0])
        elif op == "Annotation":
            header.append("Annotations: " + ann_item(x))
        elif op == "Declaration":
            kind, (n,) = args[0]
            out.append({"NamedIndividual": "Individual"}.get(kind, kind) + ": " + n)
        elif op == "SubClassOf":
            out.append(f"Class: {expr(args[0])} SubClassOf: {a}{expr(args[1])}")
        elif op in ("EquivalentClasses", "DisjointClasses"):
            out.append(f"{op}: {a}" + ", ".join(map(expr, args)))
        elif op in ("SameIndividual", "DifferentIndividuals"):
            out.append(f"{op}: {a}" + ", ".join(args))
        elif op in ("EquivalentObjectProperties", "DisjointObjectProperties",
                    "EquivalentDataProperties", "DisjointDataProperties"):
            frame = op.replace("Object", "").replace("Data", "")
            out.append(f"{frame}: {a}" + ", ".join(map(prop, args)))
        elif op == "ClassAssertion":
            out.append(f"Individual: {args[1]} Types: {a}{expr(args[0])}")
        elif op.endswith("PropertyAssertion"):
            neg = "not " if op.startswith("Negative") else ""
            value = lit(args[2]) if "Data" in op else args[2]
            out.append(f"Individual: {args[1]} Facts: {a}{neg}{prop(args[0])} {value}")
        elif op in ("ObjectPropertyDomain", "DataPropertyDomain"):
            out.append(f"{op[:-6]}: {prop(args[0])} Domain: {a}{expr(args[1])}")
        elif op == "ObjectPropertyRange":
            out.append(f"ObjectProperty: {prop(args[0])} Range: {a}{expr(args[1])}")
        elif op == "DataPropertyRange":
            out.append(f"DataProperty: {args[0]} Range: {a}{drange(args[1])}")
        elif op.endswith("ObjectProperty") and op[:-len("ObjectProperty")] in CHARACTERISTICS:
            out.append(f"ObjectProperty: {prop(args[0])} Characteristics: {a}{op[:-len('ObjectProperty')]}")
        elif op == "FunctionalDataProperty":
            out.append(f"DataProperty: {args[0]} Characteristics: {a}Functional")
        elif op == "SubObjectPropertyOf" and isinstance(args[0], tuple) and args[0][0] == "ObjectPropertyChain":
            out.append(f"ObjectProperty: {prop(args[1])} SubPropertyChain: {a}" + " o ".join(map(prop, args[0][1])))
        elif op in ("SubObjectPropertyOf", "SubDataPropertyOf", "SubAnnotationPropertyOf"):
            kind = op[3:-2]
            out.append(f"{kind}: {prop(args[0])} SubPropertyOf: {a}{prop(args[1])}")
        elif op == "InverseObjectProperties":
            out.append(f"ObjectProperty: {prop(args[0])} InverseOf: {a}{prop(args[1])}")
        elif op == "DisjointUnion":
            out.append(f"Class: {args[0]} DisjointUnionOf: {a}" + ", ".join(map(expr, args[1:])))
        elif op == "HasKey":
            props = [prop(r) for r in args[1][1]] + list(args[2][1])
            out.append(f"Class: {expr(args[0])} HasKey: {a}" + ", ".join(props))
        elif op == "DatatypeDefinition":
            out.append(f"Datatype: {args[0]} EquivalentTo: {a}{drange(args[1])}")
        elif op == "AnnotationAssertion":
            frame = "Individual" if args[1].startswith("_:") else "Class"
            out.append(f"{frame}: {args[1]} Annotations: {a}{args[0]} {args[2]}")
        elif op in ("AnnotationPropertyDomain", "AnnotationPropertyRange"):
            out.append(f"AnnotationProperty: {args[0]} {op[18:]}: {a}{args[1]}")
        else:
            raise Unsupported("Manchester axiom " + op)
    return "\n".join([" ".join(header)] + out) + "\n"

"""RDF/XML subset for the OWL test documents. No network or external entities."""
from dataclasses import dataclass
import re
import xml.etree.ElementTree as ET

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
OWL = "http://www.w3.org/2002/07/owl#"
XML = "http://www.w3.org/XML/1998/namespace"
XSD = "http://www.w3.org/2001/XMLSchema#"
TYPE = RDF + "type"


class Unsupported(ValueError):
    pass


@dataclass(frozen=True)
class Literal:
    text: str
    datatype: str = ""
    lang: str = ""


def q(ns, local):
    return "{" + ns + "}" + local


def iri(tag):
    if not tag.startswith("{"):
        raise Unsupported("unqualified name " + tag)
    return tag[1:].replace("}", "", 1)


URI = re.compile(r"^(?:([^:/?#]+):)?(?://([^/?#]*))?([^?#]*)(?:\?([^#]*))?(?:#(.*))?$", re.S)


def remove_dots(path):
    out = []
    while path:
        if path.startswith(("../", "./")):
            path = path[path.index("/") + 1:]
        elif path.startswith("/./") or path == "/.":
            path = "/" + path[3:]
        elif path.startswith("/../") or path == "/..":
            path = "/" + path[4:]
            if out:
                out.pop()
        elif path in (".", ".."):
            path = ""
        else:
            i = path.find("/", 1)
            i = len(path) if i < 0 else i
            out.append(path[:i])
            path = path[i:]
    return "".join(out)


def resolve(base, ref):
    """RFC 3986, section 5.2. RDF terms compare by exact IRI, so an empty fragment stays."""
    rs, ra, rp, rq, rf = URI.match(ref).groups()
    if rs is not None:
        s, a, p, q = rs, ra, remove_dots(rp), rq
    else:
        bs, ba, bp, bq, _ = URI.match(base).groups()
        if ra is not None:
            a, p, q = ra, remove_dots(rp), rq
        elif rp == "":
            a, p, q = ba, bp, (rq if rq is not None else bq)
        else:
            if rp.startswith("/"):
                p = remove_dots(rp)
            else:
                if ba is not None and bp == "":
                    merged = "/" + rp
                else:
                    merged = bp[:bp.rfind("/") + 1] + rp
                p = remove_dots(merged)
            a, q = ba, rq
        s = bs
    url = (s + ":" if s is not None else "") + ("//" + a if a is not None else "") + p
    if q is not None:
        url += "?" + q
    if rf is not None:
        url += "#" + rf
    return url


def context(element, base, lang):
    return (resolve(base, element.get(q(XML, "base"), "")),
            element.get(q(XML, "lang"), lang))


def read(source, document):
    root = ET.fromstring(source)
    triples = []
    used = {e.get(q(RDF, "nodeID")) for e in root.iter()}
    serial = 0

    def blank():
        nonlocal serial
        while True:
            serial += 1
            name = "b" + str(serial)
            if name not in used:
                return "_:" + name

    def resource(e, base, keys):
        refs = []
        for key in keys:
            val = e.get(q(RDF, key))
            if val is not None:
                if key == "nodeID":
                    refs.append("_:" + val)
                else:
                    refs.append(resolve(base, ("#" if key == "ID" else "") + val))
        if len(refs) > 1:
            raise Unsupported("conflicting RDF references")
        return refs[0] if refs else None

    def attributes(e, allowed, s, base, lang):
        for key, val in e.items():
            p = iri(key)
            if p in (XML + "base", XML + "lang") or p in allowed:
                continue
            if p == TYPE and s is not None:
                obj = resolve(base, val)
            elif p.startswith(RDF) or s is None:
                raise Unsupported("attribute " + p)
            else:
                obj = Literal(val, lang=lang)
            triples.append((s, p, obj))

    def node(e, base, lang):
        base, lang = context(e, base, lang)
        keys = ("about", "ID", "nodeID")
        s = resource(e, base, keys) or blank()
        if iri(e.tag) != RDF + "Description":
            triples.append((s, TYPE, iri(e.tag)))
        attributes(e, {RDF + k for k in keys}, s, base, lang)
        for child in e:
            prop(s, child, base, lang)
        return s

    def prop(s, e, base, lang):
        p = iri(e.tag)
        base, lang = context(e, base, lang)
        mode = e.get(q(RDF, "parseType"))
        dt = e.get(q(RDF, "datatype"))
        ref = resource(e, base, ("resource", "nodeID"))
        attributes(e, {RDF + k for k in ("resource", "nodeID", "parseType", "datatype")},
                   None, base, lang)
        if sum(x is not None for x in (mode, ref, dt)) > 1:
            raise Unsupported("conflicting property attributes")
        if (mode in ("Collection", "Resource") or (len(e) and mode is None)) and (
                (e.text or "").strip() or any((c.tail or "").strip() for c in e)):
            raise Unsupported("mixed RDF property content")
        if mode == "Collection":
            obj = RDF + "nil"
            for item in reversed([node(c, base, lang) for c in e]):
                head = blank()
                triples.extend([(head, RDF + "first", item), (head, RDF + "rest", obj)])
                obj = head
        elif mode == "Resource":
            obj = blank()
            for child in e:
                prop(obj, child, base, lang)
        elif mode == "Literal":
            markup = (e.text or "") + "".join(ET.tostring(c, encoding="unicode") for c in e)
            obj = Literal(markup, RDF + "XMLLiteral")
        elif mode:
            raise Unsupported("rdf:parseType=" + mode)
        elif ref is not None:
            if len(e) or (e.text or "").strip():
                raise Unsupported("nonempty resource property")
            obj = ref
        elif len(e):
            if len(e) != 1 or dt:
                raise Unsupported("invalid nested property")
            obj = node(e[0], base, lang)
        else:
            obj = Literal(e.text or "", resolve(base, dt) if dt else "", "" if dt else lang)
        triples.append((s, p, obj))

    if root.tag == q(RDF, "RDF"):
        for child in root:
            node(child, *context(root, document, ""))
    else:
        node(root, document, "")
    return list(dict.fromkeys(triples))


def write(triples):
    """Emit flat descriptions so list cells and shared blank nodes survive a round trip."""
    root = ET.Element(q(RDF, "RDF"))

    def ref(term, key):
        if term.startswith("_:"):
            return {q(RDF, "nodeID"): term[2:]}
        return {q(RDF, key): term}

    for s, p, obj in triples:
        desc = ET.SubElement(root, q(RDF, "Description"), ref(s, "about"))
        match = re.fullmatch(r"(.+[/#:]|.+?)([A-Za-z_][\w.-]*)", p)
        if not match:
            raise Unsupported("predicate QName " + p)
        child = ET.SubElement(desc, q(*match.groups()))
        if isinstance(obj, Literal):
            child.text = obj.text
            if obj.datatype:
                child.set(q(RDF, "datatype"), obj.datatype)
            if obj.lang:
                child.set(q(XML, "lang"), obj.lang)
        else:
            child.attrib.update(ref(obj, "resource"))
    return ET.tostring(root, encoding="utf-8").replace(b"\r", b"&#13;")

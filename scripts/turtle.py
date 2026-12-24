"""Turtle 1.1 and N-Triples, read into the triples of rdfxml.read and written back."""
import re

from rdfxml import RDF, XSD, Literal, Unsupported, resolve

BASE_CHARS = ("A-Za-z\u00C0-\u00D6\u00D8-\u00F6\u00F8-\u02FF\u0370-\u037D\u037F-\u1FFF\u200C-\u200D"
              "\u2070-\u218F\u2C00-\u2FEF\u3001-\uD7FF\uF900-\uFDCF\uFDF0-\uFFFD\U00010000-\U000EFFFF")
U_CHARS = BASE_CHARS + "_"
CHARS = U_CHARS + r"\-0-9\u00B7\u0300-\u036F\u203F-\u2040"
PLX = r"%[0-9A-Fa-f]{2}|\\[-_~.!$&'()*+,;=/?#@%]"
PREFIX = f"[{BASE_CHARS}](?:[{CHARS}.]*[{CHARS}])?"
LOCAL = f"(?:[{U_CHARS}:0-9]|{PLX})(?:(?:[{CHARS}.:]|{PLX})*(?:[{CHARS}:]|{PLX}))?"
Q3 = "'" * 3
LONG = r'"""(?:[^"\\]|\\.|"(?!""))*"""' + "|" + Q3 + r"(?:[^'\\]|\\.|'(?!''))*" + Q3
TOKEN = re.compile("|".join([
    r"(?P<ws>\s+|#[^\n\r]*)",
    r'(?P<iri><(?:[^<>"{}|^`\\\x00-\x20]|\\u[0-9A-Fa-f]{4}|\\U[0-9A-Fa-f]{8})*>)',
    "(?P<long>" + LONG + ")",
    r"""(?P<str>"(?:[^"\\\n\r]|\\.)*"|'(?:[^'\\\n\r]|\\.)*')""",
    r"(?P<lang>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)",
    r"(?P<dt>\^\^)",
    r"(?P<num>[+-]?(?:[0-9]+\.[0-9]*[eE][+-]?[0-9]+|\.[0-9]+[eE][+-]?[0-9]+|[0-9]+[eE][+-]?[0-9]+"
    r"|[0-9]*\.[0-9]+|[0-9]+))",
    f"(?P<blank>_:[{U_CHARS}0-9](?:[{CHARS}.]*[{CHARS}])?)",
    f"(?P<pname>(?:{PREFIX})?:(?:{LOCAL})?)",
    r"(?P<word>[A-Za-z]+)",
    r"(?P<punct>[.;,\[\]()])",
]))
ESCAPES = {"t": "\t", "b": "\b", "n": "\n", "r": "\r", "f": "\f", '"': '"', "'": "'", "\\": "\\"}


def tokens(src):
    end = 0
    for m in TOKEN.finditer(src):
        if m.start() != end:
            break
        end = m.end()
        if m.lastgroup != "ws":
            yield m.lastgroup, m.group()
    if end != len(src):
        line = src.count("\n", 0, end) + 1
        raise Unsupported(f"Turtle token at line {line}")
    yield "eof", ""


def unescape(text, strings):
    """Numeric escapes everywhere, character escapes in strings; anything else is an error."""
    out, i = [], 0
    while i < len(text):
        c = text[i]
        if c != "\\":
            out.append(c)
            i += 1
            continue
        nxt = text[i + 1:i + 2]
        if nxt in ("u", "U"):
            n = 4 if nxt == "u" else 8
            digits = text[i + 2:i + 2 + n]
            if not re.fullmatch("[0-9A-Fa-f]{%d}" % n, digits):
                raise Unsupported("Turtle escape")
            code = int(digits, 16)
            if 0xD800 <= code <= 0xDFFF or code > 0x10FFFF:
                raise Unsupported("Turtle escape of a surrogate")
            out.append(chr(code))
            i += 2 + n
        elif strings and nxt in ESCAPES:
            out.append(ESCAPES[nxt])
            i += 2
        else:
            raise Unsupported("Turtle escape \\" + nxt)
    result = "".join(out)
    if not strings and re.search(r'[<>"{}|^`\\\x00-\x20]', result):
        raise Unsupported("Turtle IRI character")
    return result


def read(source, document, ntriples=False):
    """Parse a Turtle document, or with NTRIPLES an N-Triples one. Blank nodes keep their labels;
    new ones are named _:t1, _:t2, ..."""
    if isinstance(source, bytes):
        source = source.decode("utf-8")
    source = source.lstrip("\ufeff")
    toks = list(tokens(source))
    pos = 0
    base = document
    prefix = {}
    triples = []
    labels = {}
    used = {t for k, t in toks if k == "blank"}
    serial = 0

    def peek():
        return toks[pos]

    def take(kind=None, text=None):
        nonlocal pos
        k, t = toks[pos]
        if (kind and k != kind) or (text is not None and t != text):
            raise Unsupported(f"Turtle syntax: expected {text or kind}, got {t or k}")
        pos += 1
        return t

    def fresh():
        nonlocal serial
        while True:
            serial += 1
            if "_:t" + str(serial) not in used:
                return "_:t" + str(serial)

    def iri_ref(t):
        text = unescape(t[1:-1], False)
        if ntriples and not re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", text):
            raise Unsupported("N-Triples relative IRI")
        return resolve(base, text)

    def pname(t):
        p, _, local = t.partition(":")
        if p + ":" not in prefix:
            raise Unsupported("Turtle prefix " + p + ":")
        local = re.sub(r"\\(.)", r"\1", local)
        return prefix[p + ":"] + local

    def iri():
        k, t = peek()
        if k == "iri":
            take()
            return iri_ref(t)
        if k == "pname":
            take()
            return pname(t)
        raise Unsupported("Turtle syntax: expected IRI, got " + (t or k))

    def blank_label(t):
        if t not in labels:
            labels[t] = "_:" + t[2:]
        return labels[t]

    def literal():
        k, t = peek()
        take()
        if k == "num":
            if re.search(r"[eE]", t):
                dt = XSD + "double"
            elif "." in t:
                dt = XSD + "decimal"
            else:
                dt = XSD + "integer"
            return Literal(t, dt)
        if k == "word" and t in ("true", "false"):
            return Literal(t, XSD + "boolean")
        text = t[3:-3] if k == "long" else t[1:-1]
        text = unescape(text, True)
        k2, t2 = peek()
        if k2 == "lang":
            take()
            return Literal(text, lang=t2[1:])
        if k2 == "dt":
            take()
            return Literal(text, iri())
        return Literal(text)

    def collection():
        take("punct", "(")
        items = []
        while peek() != ("punct", ")"):
            items.append(obj())
        take("punct", ")")
        head = RDF + "nil"
        cells = [fresh() for _ in items]
        for i, (cell, item) in enumerate(zip(cells, items)):
            triples.append((cell, RDF + "first", item))
            triples.append((cell, RDF + "rest", cells[i + 1] if i + 1 < len(cells) else RDF + "nil"))
        return cells[0] if cells else head

    def property_list(s):
        take("punct", "[")
        if peek() != ("punct", "]"):
            predicates(s)
        take("punct", "]")
        return s

    def subject():
        k, t = peek()
        if k == "blank":
            take()
            return blank_label(t)
        if (k, t) == ("punct", "["):
            return property_list(fresh())
        if (k, t) == ("punct", "("):
            return collection()
        return iri()

    def obj():
        k, t = peek()
        if k in ("iri", "pname"):
            return iri()
        if k == "blank":
            take()
            return blank_label(t)
        if (k, t) == ("punct", "["):
            return property_list(fresh())
        if (k, t) == ("punct", "("):
            return collection()
        if k in ("str", "long", "num") or (k == "word" and t in ("true", "false")):
            return literal()
        raise Unsupported("Turtle syntax: unexpected " + (t or k))

    def verb():
        if peek() == ("word", "a"):
            take()
            return RDF + "type"
        return iri()

    def predicates(s):
        while True:
            p = verb()
            while True:
                o = obj()
                triples.append((s, p, o))
                if peek() != ("punct", ","):
                    break
                take()
            while peek() == ("punct", ";"):
                take()
            if peek() in (("punct", "."), ("punct", "]"), ("eof", "")):
                return

    if ntriples:
        while peek()[0] != "eof":
            terms = []
            for position in range(3):
                k, t = peek()
                if k == "iri":
                    terms.append(iri_ref(take()))
                elif k == "blank" and position != 1:
                    terms.append(blank_label(take()))
                elif k == "str" and t.startswith('"') and position == 2:
                    terms.append(literal())
                else:
                    raise Unsupported("N-Triples term " + (t or k))
            take("punct", ".")
            triples.append(tuple(terms))
        return list(dict.fromkeys(triples))
    while peek()[0] != "eof":
        k, t = peek()
        if (k == "word" and t in ("@prefix", "@base")) or (k == "lang" and t in ("@prefix", "@base")):
            take()
            if t == "@prefix":
                name = take("pname")
                if not name.endswith(":"):
                    raise Unsupported("Turtle prefix declaration")
                prefix[name] = iri_ref(take("iri"))
            else:
                base = iri_ref(take("iri"))
            take("punct", ".")
        elif k in ("word", "pname") and t.upper() in ("PREFIX", "BASE") and toks[pos + 1][0] in ("pname", "iri"):
            take()
            if t.upper() == "PREFIX":
                name = take("pname")
                prefix[name] = iri_ref(take("iri"))
            else:
                base = iri_ref(take("iri"))
        else:
            k, t = peek()
            bare = (k, t) == ("punct", "[")
            s = subject()
            if bare and peek() == ("punct", "."):
                take()
                continue
            predicates(s)
            take("punct", ".")
    return list(dict.fromkeys(triples))


def write(triples):
    """N-Triples, which is also Turtle: one triple per line, every term in full."""
    def term(x):
        if isinstance(x, Literal):
            text = (x.text.replace("\\", "\\\\").replace('"', '\\"')
                    .replace("\n", "\\n").replace("\r", "\\r"))
            out = '"' + text + '"'
            if x.lang:
                return out + "@" + x.lang
            if x.datatype:
                return out + "^^<" + x.datatype + ">"
            return out
        if x.startswith("_:"):
            return x
        return "<" + x + ">"
    return "".join(f"{term(s)} {term(p)} {term(o)} .\n" for s, p, o in triples)

"""XML Schema regular expressions (XSD 1.1 Part 2, appendix G), for the `pat` atom of the worker.

`parse` reads a pattern into a tree; `encode` writes the tree in the prefix notation that
`Dali.Re.parse` reads. Character classes become lists of code point ranges here, including the
Unicode categories (from Python's unicodedata, whose Unicode version is newer than the one XSD
names; no test depends on the difference). `matches` runs the same derivatives as Dali/Regex.lean,
so the readers can check literals of the string datatypes."""
from functools import lru_cache
import sys
import unicodedata

from rdfxml import Unsupported

MAX = 0x10FFFF
# The characters of XML: strings have no others
XMLCHAR = [(0x9, 0xA), (0xD, 0xD), (0x20, 0xD7FF), (0xE000, 0xFFFD), (0x10000, MAX)]
NAME_START = [(0x3A, 0x3A), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A), (0xC0, 0xD6), (0xD8, 0xF6),
              (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F),
              (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]
NAME = NAME_START + [(0x2D, 0x2E), (0x30, 0x39), (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)]
SPACE = [(0x9, 0xA), (0xD, 0xD), (0x20, 0x20)]
BLOCKS = {"BasicLatin": (0x0, 0x7F), "Latin-1Supplement": (0x80, 0xFF), "LatinExtended-A": (0x100, 0x17F),
          "LatinExtended-B": (0x180, 0x24F), "IPAExtensions": (0x250, 0x2AF), "Greek": (0x370, 0x3FF),
          "GreekandCoptic": (0x370, 0x3FF), "Cyrillic": (0x400, 0x4FF), "Armenian": (0x530, 0x58F),
          "Hebrew": (0x590, 0x5FF), "Arabic": (0x600, 0x6FF), "Devanagari": (0x900, 0x97F),
          "Thai": (0xE00, 0xE7F), "Hiragana": (0x3040, 0x309F), "Katakana": (0x30A0, 0x30FF),
          "CJKUnifiedIdeographs": (0x4E00, 0x9FFF), "HangulSyllables": (0xAC00, 0xD7AF)}


def norm(rs):
    """Sorted, disjoint and not adjacent ranges"""
    out = []
    for lo, hi in sorted(rs):
        if out and lo <= out[-1][1] + 1:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


def complement(rs):
    out, at = [], 0
    for lo, hi in norm(rs):
        if lo > at:
            out.append((at, lo - 1))
        at = hi + 1
    if at <= MAX:
        out.append((at, MAX))
    return out


def meet(a, b):
    return complement(complement(a) + complement(b))


def minus(a, b):
    return meet(a, complement(b))


@lru_cache(maxsize=None)
def category(name):
    """The code points of a general category (`L`) or subcategory (`Lu`)"""
    out, start = [], None
    for c in range(MAX + 2):
        inside = c <= MAX and unicodedata.category(chr(c)).startswith(name)
        if inside and start is None:
            start = c
        elif not inside and start is not None:
            out.append((start, c - 1))
            start = None
    if not out and name not in ("Cn", "Co", "Cs"):
        raise Unsupported("pattern category " + name)
    return out


def property_class(name):
    if name.startswith("Is"):
        if name[2:] not in BLOCKS:
            raise Unsupported("pattern block " + name)
        return [BLOCKS[name[2:]]]
    if len(name) in (1, 2) and name[0] in "LMNPSZC":
        return category(name)
    raise Unsupported("pattern property " + name)


def multi(c):
    """The class of a multi-character escape \\c"""
    lower = {"s": lambda: SPACE, "i": lambda: NAME_START, "c": lambda: NAME,
             "d": lambda: category("Nd"),
             "w": lambda: complement(category("P") + category("Z") + category("C"))}
    if c.lower() not in lower:
        return None
    rs = norm(lower[c.lower()]())
    return complement(rs) if c.isupper() else rs


SINGLE = {"n": 0xA, "r": 0xD, "t": 0x9}
META = set("\\|.-^?*+{}()[]")  # may be escaped
SPECIAL = set("\\|.?*+{}()[]")  # need an escape outside a class


class Parser:
    def __init__(self, pattern):
        self.s, self.i = pattern, 0

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else None

    def take(self):
        c = self.peek()
        if c is None:
            raise Unsupported("pattern ends early")
        self.i += 1
        return c

    def regex(self):
        branches = [self.branch()]
        while self.peek() == "|":
            self.i += 1
            branches.append(self.branch())
        return branches[0] if len(branches) == 1 else ("alt", branches)

    def branch(self):
        pieces = []
        while self.peek() not in (None, "|", ")"):
            pieces.append(self.piece())
        return ("seq", pieces)

    def piece(self):
        atom = self.atom()
        c = self.peek()
        if c == "?":
            self.i += 1
            return ("rep", atom, 0, 1)
        if c == "*":
            self.i += 1
            return ("rep", atom, 0, None)
        if c == "+":
            self.i += 1
            return ("rep", atom, 1, None)
        if c == "{":
            self.i += 1
            lo = self.number()
            hi = lo
            if self.peek() == ",":
                self.i += 1
                hi = None if self.peek() == "}" else self.number()
            if self.take() != "}" or (hi is not None and hi < lo):
                raise Unsupported("pattern quantifier")
            return ("rep", atom, lo, hi)
        return atom

    def number(self):
        start = self.i
        while self.peek() is not None and self.peek().isdigit():
            self.i += 1
        if start == self.i:
            raise Unsupported("pattern quantifier")
        return int(self.s[start:self.i])

    def atom(self):
        c = self.take()
        if c == "(":
            r = self.regex()
            if self.take() != ")":
                raise Unsupported("pattern parenthesis")
            return r
        if c == "[":
            return ("cls", self.class_expr())
        if c == ".":
            return ("cls", complement([(0xA, 0xA), (0xD, 0xD)]))
        if c == "\\":
            return ("cls", self.escape())
        if c in SPECIAL:
            raise Unsupported("pattern character " + c)
        return ("cls", [(ord(c), ord(c))])

    def escape(self):
        c = self.take()
        if c in SINGLE:
            return [(SINGLE[c], SINGLE[c])]
        # ORE 9600 also quotes a literal tilde. Accept this spelling
        # without treating arbitrary unknown escapes as literals.
        if c in META or c == "~":
            return [(ord(c), ord(c))]
        if c in "pP":
            if self.take() != "{":
                raise Unsupported("pattern property")
            end = self.s.find("}", self.i)
            if end < 0:
                raise Unsupported("pattern property")
            rs = property_class(self.s[self.i:end])
            self.i = end + 1
            return complement(rs) if c == "P" else rs
        rs = multi(c)
        if rs is None:
            raise Unsupported("pattern escape \\" + c)
        return rs

    def class_expr(self):
        """After '[': a positive or negative group, possibly minus a nested class"""
        negative = self.peek() == "^"
        if negative:
            self.i += 1
        rs, first = [], True
        while True:
            c = self.peek()
            if c is None:
                raise Unsupported("pattern class")
            if c == "]" and not first:
                self.i += 1
                break
            if c == "-" and self.s[self.i + 1:self.i + 2] == "[":
                self.i += 2
                sub = self.class_expr()
                if self.take() != "]":
                    raise Unsupported("pattern subtraction")
                rs = minus(complement(rs) if negative else rs, sub)
                return norm(rs)
            lo = self.class_char(first)
            first = False
            if isinstance(lo, list):
                rs += lo
                continue
            if self.peek() == "-" and self.s[self.i + 1:self.i + 2] not in ("]", "["):
                self.i += 1
                hi = self.class_char(False)
                if isinstance(hi, list) or hi < lo:
                    raise Unsupported("pattern range")
                rs.append((lo, hi))
            else:
                rs.append((lo, lo))
        return norm(complement(rs) if negative else rs)

    def class_char(self, first):
        """A code point, or a list of ranges for an escape of a class"""
        c = self.take()
        if c == "\\":
            rs = self.escape()
            return rs[0][0] if len(rs) == 1 and rs[0][0] == rs[0][1] else rs
        if c == "[":
            raise Unsupported("pattern class character [")
        return ord(c)


def parse(pattern):
    p = Parser(pattern)
    r = p.regex()
    if p.peek() is not None:
        raise Unsupported("pattern " + pattern)
    return r


def literal(s):
    return ("seq", [("cls", [(ord(c), ord(c))]) for c in s])


def encode(r):
    """The prefix notation of Dali.Re.parse"""
    out = []

    def go(r):
        op = r[0]
        if op == "cls":
            rs = norm(r[1])
            if not rs:
                out.append("0")
                return
            out.append(f"c {len(rs)}")
            out.extend(f"{lo} {hi}" for lo, hi in rs)
        elif op in ("seq", "alt", "both"):
            parts = r[1]
            if not parts:
                out.append("1" if op == "seq" else "0")
                return
            for part in parts[:-1]:
                out.append({"seq": "s", "alt": "a", "both": "i"}[op])
                go(part)
            go(parts[-1])
        elif op == "rep":
            _, a, lo, hi = r
            out.append(f"r {lo} {'-' if hi is None else hi}")
            go(a)
        else:
            raise ValueError(op)
    go(r)
    return " ".join(out)


# The same derivatives as Dali/Regex.lean, on the tree

def nullable(r):
    op = r[0]
    if op == "cls":
        return False
    if op == "seq":
        return all(nullable(a) for a in r[1])
    if op == "alt":
        return any(nullable(a) for a in r[1])
    if op == "both":
        return all(nullable(a) for a in r[1])
    return r[2] == 0 or nullable(r[1])


NONE, EPS = ("alt", []), ("seq", [])


def deriv(c, r):
    op = r[0]
    if op == "cls":
        return EPS if any(lo <= c <= hi for lo, hi in r[1]) else NONE
    if op == "seq":
        if not r[1]:
            return NONE
        head, tail = r[1][0], ("seq", r[1][1:])
        d = ("seq", [deriv(c, head), tail])
        return ("alt", [d, deriv(c, tail)]) if nullable(head) else d
    if op in ("alt", "both"):
        return (op, [deriv(c, a) for a in r[1]])
    _, a, lo, hi = r
    if hi == 0:
        return NONE
    return ("seq", [deriv(c, a), ("rep", a, max(lo - 1, 0), None if hi is None else hi - 1)])


def empty(r):
    """r certainly matches nothing"""
    op = r[0]
    if op == "cls":
        return not r[1]
    if op == "seq":
        return any(empty(a) for a in r[1])
    if op == "alt":
        return all(empty(a) for a in r[1])
    if op == "both":
        return any(empty(a) for a in r[1])
    return False if r[2] == 0 else empty(r[1])


def simplify(r):
    op = r[0]
    if op in ("seq", "alt", "both"):
        parts = [simplify(a) for a in r[1]]
        if op == "seq":
            if any(empty(a) for a in parts):
                return NONE
            parts = [a for a in parts if a != EPS]
        elif op == "alt":
            parts = [a for a in parts if not empty(a)]
            seen = []
            for a in parts:
                if a not in seen:
                    seen.append(a)
            parts = seen
        elif any(empty(a) for a in parts):
            return NONE
        return parts[0] if len(parts) == 1 and op != "both" or (op == "both" and len(parts) == 1) else (op, parts)
    if op == "rep":
        return ("rep", simplify(r[1]), r[2], r[3])
    return r


def matches(r, s):
    for ch in s:
        r = simplify(deriv(ord(ch), r))
        if empty(r):
            return False
    return nullable(r)


def any_char(lo=0, hi=None):
    return ("rep", ("cls", XMLCHAR), lo, hi)


if __name__ == "__main__":
    tree = parse(sys.argv[1])
    print(encode(tree))
    for s in sys.argv[2:]:
        print(s, matches(tree, s))

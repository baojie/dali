#!/usr/bin/env python3
"""Ask Dali Reasoner questions about an ontology from the command line.

    scripts/dali.py check FILE                 is the ontology consistent?
    scripts/dali.py classify FILE              subclass relations and unsatisfiable classes
    scripts/dali.py sat FILE CLASS             can CLASS have a member?
    scripts/dali.py sub FILE CLASS1 CLASS2     is every CLASS1 a CLASS2?
    scripts/dali.py type FILE NAME CLASS       is individual NAME a CLASS?

CLASS is a Manchester class expression, for example "Person and hasChild some Doctor".
FILE is in Manchester, functional or OWL/XML syntax; `check` and `classify` also read RDF/XML
and Turtle. Imports are not followed. `scripts/tour.py` is the guided tutorial.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import functional
import manchester
import ore
import owl
import owlxml
import syntax
from rdfxml import OWL, Unsupported

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / ".lake/build/bin/daliowl"
PROBE = "urn:dali:probe"

TEXT = {
    "en": {
        "yes": "YES", "no": "NO", "unknown": "UNKNOWN",
        "proof": "proved: it holds in every model of the ontology",
        "counter": "counter-model below: it satisfies every axiom, yet the statement fails at x{root}",
        "model": "example model below, checked against every axiom",
        "refute": "proved: no model exists",
        "model-title": "model",
        "nothing": "(no class)",
        "unsat-class": "unsatisfiable (can never have a member)",
        "empty": "no subclass relations between named classes",
    },
    "zh": {
        "yes": "是", "no": "否", "unknown": "不知道",
        "proof": "已证明：在本体的每一个模型里都成立",
        "counter": "下面是反例模型：它满足全部公理，但结论在 x{root} 处不成立",
        "model": "下面是一个实例模型，已逐条公理核对过",
        "refute": "已证明：不存在任何模型",
        "model-title": "模型",
        "nothing": "（不属于任何类）",
        "unsat-class": "不可满足（永远不可能有成员）",
        "empty": "命名类之间没有子类关系",
    },
}

COLOR = sys.stdout.isatty() and "NO_COLOR" not in os.environ


def paint(code, text):
    return f"\033[{code}m{text}\033[0m" if COLOR else text


def default_lang():
    env = os.environ.get("LC_ALL") or os.environ.get("LC_MESSAGES") or os.environ.get("LANG") or ""
    return "zh" if env.startswith("zh") else "en"


def build():
    """Build the Lean worker; the first build compiles and checks every proof. Quiet unless it fails."""
    if not BINARY.exists():
        print("Building the reasoner once (a few minutes) / 首次构建推理机（几分钟）…", file=sys.stderr)
    done = subprocess.run(["lake", "build", "daliowl"], cwd=ROOT, capture_output=True, text=True)
    if done.returncode:
        raise RuntimeError("lake build daliowl failed\n" + done.stdout + done.stderr)


def run(task, timeout):
    done = subprocess.run([str(BINARY)], input=json.dumps(task) + "\n", capture_output=True,
                          text=True, timeout=timeout)
    if done.returncode:
        raise RuntimeError(done.stderr.strip() or f"reasoner exited with status {done.returncode}")
    return done.stdout.rstrip("\n")


class Ontology:
    def __init__(self, path):
        self.path = Path(path)
        self.data = self.path.read_bytes()
        self.kind = syntax.sniff(self.data)

    def tree(self):
        if self.kind == "manchester":
            return manchester.read(self.data)
        if self.kind == "functional":
            return functional.parse(self.data.decode())
        if self.kind == "owlxml":
            return owlxml.read(self.data, self.path.resolve().as_uri())
        raise Unsupported("questions about classes need Manchester, functional or OWL/XML syntax")

    def text(self, extra=None):
        """Functional syntax of the document, plus the Manchester frames in EXTRA."""
        docs = [self.tree()]
        if extra:
            docs.append(self.fragment(extra))

        def no_imports(iri):
            raise Unsupported("imports are not followed: " + iri)

        return functional.write(functional.merge(docs, no_imports))

    def fragment(self, frames):
        head = "".join(f"Prefix: {p} <{v}>\n" for p, v in self.tree()[0].items())
        return manchester.read((head + "Ontology:\n" + frames).encode())

    def short(self, name):
        """The local part of an IRI."""
        return re.split(r"[#/]", name.rstrip("#/"))[-1] if "://" in name else name

    # Each question returns (verdict, certificate, model or None).

    def ask(self, premises_extra=None, goal=None, timeout=60):
        if self.kind in syntax.TRIPLES:
            if premises_extra or goal:
                self.tree()  # raises with the reason
            task = owl.problem(syntax.triples(self.data, self.path.resolve().as_uri()), headers="ignore")
        else:
            conclusion = None
            if goal:
                header = "".join(f"Prefix({p}=<{v}>)\n" for p, v in self.tree()[0].items())
                conclusion = header + functional.write(functional.merge([self.fragment(goal)], None))
            task = functional.problem(self.text(premises_extra), conclusion)
        out = run(dict(task, show=True), timeout).split("\n")
        fields = out[0].split("\t")
        verdict, certificate = fields[:2]
        if verdict == "unknown" and len(fields) > 2:
            certificate = fields[2]  # the reason
        model = json.loads(out[1]) if len(out) > 1 else None
        return verdict, certificate, model

    def check(self, **kw):
        return self.ask(**kw)

    def sat(self, cls, **kw):
        return self.ask(premises_extra=f"Individual: <{PROBE}>\n    Types: {cls}\n", **kw)

    def sub(self, lower, upper, **kw):
        return self.ask(goal=f"Class: {lower}\n    SubClassOf: {upper}\n", **kw)

    def type(self, name, cls, **kw):
        return self.ask(goal=f"Individual: {name}\n    Types: {cls}\n", **kw)

    def classify(self, timeout=60):
        """(consistent, subclass pairs, unsatisfiable classes, undecided classes) by short name."""
        if self.kind in syntax.TRIPLES:
            triples = syntax.triples(self.data, self.path.resolve().as_uri())
            kb = owl.problem(triples, headers="ignore")["premises"]
        else:
            kb = functional.problem(self.text(), classify=True)["premises"]
        names = ore.names_in(kb, set())
        if self.kind not in syntax.TRIPLES:
            names |= set(re.findall(r"Declaration\(\s*Class\(\s*<([^>]*)>\s*\)\s*\)", self.text()))
        names = sorted(n for n in names - {OWL + "Thing", OWL + "Nothing"} if ":" in n and " " not in n)
        if any(ore.datatypes.OBJECT == y for x in kb for y in x[1:]):
            kb = kb + [["sub", ["atom", a], ore.datatypes.OBJECT] for a in names]
        state, subs, unsat, unknown = ore.parse(run({"premises": kb, "classify": names}, timeout))
        named = set(names)
        return (state == "consistent",
                sorted((self.short(a), self.short(b)) for a, b in subs if a in named and b in named),
                sorted(self.short(a) for a in unsat if a in named),
                sorted(self.short(a) for a in unknown))


def model_lines(onto, model):
    """One line per element: who it is, its classes, and its outgoing edges."""
    def own(name):
        # Keep the user's names; drop the helpers the translation introduces
        return " " not in name and ("://" in name or name.startswith("urn:") and name != PROBE)

    rows = []
    for i, node in enumerate(model["nodes"]):
        who = list(dict.fromkeys(onto.short(n) for n in node["names"] if own(n)))
        if PROBE in node["names"]:
            who.append("?")
        head = f"x{i}" + (f" ({', '.join(who)})" if who else "")
        if node["value"] is not None:
            head += " = " + node["value"]
        classes = list(dict.fromkeys(onto.short(c) for c in node["labels"] if own(c)))
        rows.append((head, classes, node["value"] is not None))
    out = []
    for i, (head, classes, is_value) in enumerate(rows):
        edges = [f"{onto.short(r)} → x{j}" for s, r, j in model["edges"] if s == i and own(r)]
        out.append((head, classes, is_value, edges))
    return out


def show_answer(onto, answer, lang):
    t = TEXT[lang]
    verdict, certificate, model = answer
    word = {"true": ("yes", "1;32"), "false": ("no", "1;31")}.get(verdict, ("unknown", "1;33"))
    if verdict == "true":
        why = t["proof"] if certificate == "proof" else t["model"]
    elif verdict == "false":
        why = t["refute"] if certificate == "proof" else t["counter"].format(root=model and model["root"])
    else:
        why = "" if certificate == "none" else certificate
    print(f"  {paint(word[1], t[word[0]])}  {why}")
    if model:
        rows = model_lines(onto, model)
        width = max(len(h) for h, *_ in rows)
        print(paint("2", f"  ── {t['model-title']} " + "─" * 40))
        for head, classes, is_value, edges in rows:
            what = "" if is_value else ", ".join(classes) or t["nothing"]
            line = f"  {head.ljust(width)}  {what}"
            if edges:
                line += "    " + paint("36", "  ".join(edges))
            print(line.rstrip())


def show_classification(result, lang):
    t = TEXT[lang]
    consistent, subs, unsat, unknown = result
    if not consistent:
        print("  " + paint("1;31", t["refute"]))
        return
    for a, b in subs:
        print(f"  {a} ⊑ {b}")
    for a in unsat:
        print(f"  {a}: " + paint("1;31", t["unsat-class"]))
    for a in unknown:
        print(f"  {a}: " + paint("1;33", t["unknown"]))
    if not (subs or unsat or unknown):
        print("  " + t["empty"])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["check", "classify", "sat", "sub", "type"])
    parser.add_argument("file")
    parser.add_argument("args", nargs="*")
    parser.add_argument("--lang", choices=["en", "zh"], default=default_lang())
    parser.add_argument("--timeout", type=float, default=60, help="seconds (default 60)")
    args = parser.parse_args(argv)
    arity = {"check": 0, "classify": 0, "sat": 1, "sub": 2, "type": 2}[args.command]
    if len(args.args) != arity:
        parser.error(f"{args.command} takes {arity} argument(s) after the file")
    try:
        build()
        onto = Ontology(args.file)
        if args.command == "classify":
            show_classification(onto.classify(timeout=args.timeout), args.lang)
        else:
            answer = getattr(onto, args.command)(*args.args, timeout=args.timeout)
            show_answer(onto, answer, args.lang)
    except subprocess.TimeoutExpired:
        sys.exit(f"{TEXT[args.lang]['unknown']}: timeout ({args.timeout:g} s)")
    except (Unsupported, OSError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")


if __name__ == "__main__":
    main()

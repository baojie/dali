"""Focused RDF, OWL and certificate regressions. No downloaded test data needed."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import owl
import rdfxml
from rdfxml import RDF, RDFS, OWL, TYPE, XSD, Literal, Unsupported
import stage3

BASE = "https://example.org/kb"


def xml(content):
    return f'''<!DOCTYPE rdf:RDF [<!ENTITY base "{BASE}#">]>
    <rdf:RDF xmlns:rdf="{RDF}" xmlns:rdfs="{RDFS}" xmlns:owl="{OWL}"
             xmlns:k="&base;" xml:base="{BASE}">{content}</rdf:RDF>'''.encode()


def graph(content):
    return rdfxml.read(xml(content), BASE)


class Reader(unittest.TestCase):
    def test_triples(self):
        triples = graph("""
          <owl:Class rdf:ID="A" xml:lang="en">
            <rdfs:label>A &amp; B</rdfs:label>
            <rdfs:subClassOf rdf:resource="&base;B"/>
            <k:p rdf:nodeID="shared"/>
          </owl:Class>
          <rdf:Description rdf:nodeID="shared" xml:base="other">
            <k:q rdf:resource="#x"/>
            <k:n rdf:datatype="urn:t">42</k:n>
          </rdf:Description>""")
        a = BASE + "#A"
        self.assertEqual(set(triples), {
            (a, TYPE, OWL + "Class"),
            (a, RDFS + "label", Literal("A & B", lang="en")),
            (a, RDFS + "subClassOf", BASE + "#B"),
            (a, BASE + "#p", "_:shared"),
            ("_:shared", BASE + "#q", "https://example.org/other#x"),
            ("_:shared", BASE + "#n", Literal("42", "urn:t"))})
        self.assertEqual(triples, rdfxml.read(rdfxml.write(triples), BASE))

    def test_collection(self):
        triples = graph("""
          <owl:Class rdf:ID="A"><owl:intersectionOf rdf:parseType="Collection">
            <owl:Class rdf:about="#B"/>
            <owl:Restriction>
              <owl:onProperty rdf:resource="#r"/>
              <owl:someValuesFrom rdf:resource="#C"/>
            </owl:Restriction>
          </owl:intersectionOf></owl:Class>""")
        a = ["atom", BASE + "#A"]
        b = ["and", ["atom", BASE + "#B"], ["ex", BASE + "#r", ["atom", BASE + "#C"]]]
        self.assertEqual(owl.problem(triples)["premises"], [["sub", a, b], ["sub", b, a]])
        self.assertEqual(owl.problem(triples), owl.problem(rdfxml.read(rdfxml.write(triples), BASE)))

    def test_import_cycle_and_blank_node_scope(self):
        with tempfile.TemporaryDirectory() as d:
            files = {}
            for name, target in [("a", "b"), ("b", "a")]:
                path = Path(d) / name
                files[BASE + "#" + name] = path
                path.write_bytes(xml(f"""
                  <owl:Ontology rdf:about="#{name}"><owl:imports rdf:resource="#{target}"/></owl:Ontology>
                  <owl:Thing rdf:nodeID="same"/>"""))
            triples = stage3.closure([BASE + "#a"], files)
            self.assertEqual(len({s for s, p, o in triples if o == OWL + "Thing"}), 2)
            with self.assertRaisesRegex(Unsupported, "unresolved"):
                stage3.closure([BASE + "#missing"], files)

    def test_chain(self):
        def graph(*roles):
            out = [("urn:p", OWL + "propertyChainAxiom", "_:l0"),
                   ("_:i", OWL + "inverseOf", "urn:r")]
            for k, r in enumerate(roles):
                rest = f"_:l{k + 1}" if k + 1 < len(roles) else RDF + "nil"
                out += [(f"_:l{k}", RDF + "first", r), (f"_:l{k}", RDF + "rest", rest)]
            return out
        self.assertEqual(owl.problem(graph("urn:q", "_:i"))["premises"], [
            ["chain", ["urn:q", "inverse urn:r"], "urn:p"], ["inv", "urn:r", "inverse urn:r"]])
        # A chain of one role, and an inverse expression that no axiom uses
        for roles in (["_:i"], ["urn:q", "urn:q"]):
            with self.assertRaises(Unsupported):
                owl.problem(graph(*roles))

    def test_unsupported(self):
        for source in ['<owl:DatatypeProperty rdf:ID="p"/>',
                       '<owl:Class rdf:ID="C"><owl:hasKey rdf:resource="#x"/></owl:Class>',
                       '<owl:Ontology/>',
                       '<owl:Class rdf:ID="A"><rdfs:comment>note</rdfs:comment></owl:Class>']:
            with self.subTest(source=source), self.assertRaises(Unsupported):
                owl.problem([], graph(source))
        with self.assertRaises(Unsupported):
            graph('<rdf:Description rdf:ID="x" rdf:about="#y"/>')
        with self.assertRaisesRegex(Unsupported, "cyclic"):
            owl.problem([("A", OWL + "oneOf", "_:b"), ("_:b", RDF + "first", "a"),
                         ("_:b", RDF + "rest", "_:b")])

    def test_levels(self):
        case = stage3.Case("x", "ConsistencyTest", ["Full"], {"inputDocument": [], "conclusionDocument": []}, False)
        with self.assertRaisesRegex(Unsupported, "Full"):
            stage3.prepare(case, {})
        with self.assertRaisesRegex(RuntimeError, "missing document"):
            stage3.prepare(case._replace(levels=["Full", "DL"]), {})


class Certificates(unittest.TestCase):
    def check(self, premises, goals, expected):
        task = owl.problem(premises, goals)
        proc = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                              text=True, capture_output=True, check=True, timeout=10)
        self.assertEqual(proc.stdout.strip().split("\t")[:2], expected.split(), task)

    def test_role_goals(self):
        for goal in [("r", RDFS + "subPropertyOf", "s"), ("r", OWL + "inverseOf", "s"),
                     ("r", TYPE, OWL + "TransitiveProperty"), ("r", TYPE, OWL + "SymmetricProperty")]:
            with self.subTest(goal=goal):
                self.check([goal], [goal], "true proof")
                self.check([], [goal], "false countermodel")

    def test_conjunction(self):
        ab = ("A", RDFS + "subClassOf", "B")
        bc = ("B", RDFS + "subClassOf", "C")
        ac = ("A", RDFS + "subClassOf", "C")
        self.check([ab, bc], [ac, ab], "true proof")
        self.check([ab], [ab, ac], "false countermodel")
        self.check([("a", TYPE, "A"), ab], [("a", TYPE, "B")], "true proof")

    def test_assertions(self):
        facts = [("a", "r", "b"), ("a", "r", "c"), ("r", TYPE, OWL + "FunctionalProperty")]
        self.check(facts, [("b", OWL + "sameAs", "c")], "true proof")
        self.check(facts, None, "true model")
        self.check(facts + [("b", OWL + "differentFrom", "c")], None, "false proof")
        inv = [("a", "r", "b"), ("c", "r", "b"), ("r", TYPE, OWL + "InverseFunctionalProperty")]
        self.check(inv, [("a", OWL + "sameAs", "c")], "true proof")

    def test_anonymous_conclusion(self):
        facts = [("a", "r", "b"), ("b", "r", "c")]
        query = [("a", "r", "_:x"), ("_:x", "r", "_:y")]
        self.check(facts, query, "true proof")
        self.check(facts[:1], query, "false countermodel")
        with self.assertRaises(Unsupported):
            owl.problem(facts, query + [("b", "p", "_:y")])

    def test_property_hierarchy(self):
        facts = [("a", "r", "b"), ("r", RDFS + "subPropertyOf", "s"),
                 ("s", OWL + "equivalentProperty", "t"), ("t", OWL + "inverseOf", "u"),
                 ("t", RDFS + "domain", "D"), ("t", RDFS + "range", "E")]
        self.check(facts, [("a", TYPE, "D"), ("b", TYPE, "E"), ("b", "u", "a")], "true proof")
        self.check(facts, [("r", RDFS + "subPropertyOf", "t")], "true proof")
        self.check(facts, [("t", RDFS + "subPropertyOf", "r")], "false countermodel")

    def test_disjointness_and_enumeration(self):
        facts = graph("""
          <owl:Class rdf:ID="A">
            <owl:oneOf rdf:parseType="Collection">
              <owl:Thing rdf:about="#a"/><owl:Thing rdf:about="#b"/>
            </owl:oneOf>
            <owl:disjointWith rdf:resource="#B"/>
          </owl:Class>
          <owl:AllDifferent>
            <owl:distinctMembers rdf:parseType="Collection">
              <owl:Thing rdf:about="#a"/><owl:Thing rdf:about="#b"/>
            </owl:distinctMembers>
          </owl:AllDifferent>""")
        a, b = BASE + "#a", BASE + "#b"
        self.check(facts, [(a, TYPE, BASE + "#A"), (a, OWL + "differentFrom", b)], "true proof")
        self.check(facts + [(a, TYPE, BASE + "#B")], None, "false proof")

    def test_expansion_budget(self):
        self.check([("A", RDFS + "subClassOf", "_:r"), ("_:r", OWL + "onProperty", "r"),
                    ("_:r", OWL + "minCardinality", Literal("60000", XSD + "integer"))],
                   None, "unknown none")


if __name__ == "__main__":
    unittest.main()

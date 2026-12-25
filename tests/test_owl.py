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

    def test_role_axioms(self):
        r = BASE + "#r"
        for name, axiom in [
            ("ReflexiveProperty", ["sub", ["top"], ["self", r]]),
            ("IrreflexiveProperty", ["sub", ["top"], ["neg", ["self", r]]]),
            ("AsymmetricProperty", ["disj", r, "inverse " + r])]:
            triples = graph(f'<owl:{name} rdf:ID="r"/>')
            self.assertEqual(owl.problem(triples)["premises"][0], axiom)
        triples = graph("""
          <owl:AllDisjointProperties><owl:members rdf:parseType="Collection">
            <rdf:Description rdf:about="#r"/><rdf:Description rdf:about="#s"/>
            <rdf:Description rdf:about="#t"/></owl:members></owl:AllDisjointProperties>""")
        self.assertEqual(len(owl.problem(triples)["premises"]), 3)

    def test_owl2_classes(self):
        r, c = BASE + "#r", ["atom", BASE + "#C"]
        def restriction(body):
            return graph(f"""<owl:Class rdf:ID="A"><rdfs:subClassOf><owl:Restriction>
              <owl:onProperty rdf:resource="#r"/>{body}
              </owl:Restriction></rdfs:subClassOf></owl:Class>""")
        def right(body):
            return owl.problem(restriction(body))["premises"][0][2]
        self.assertEqual(right("<owl:hasSelf>true</owl:hasSelf>"), ["self", r])
        card = "<owl:{0}>2</owl:{0}><owl:onClass rdf:resource='#C'/>"
        self.assertEqual(right(card.format("maxQualifiedCardinality")), ["max", 2, r, c])
        self.assertEqual(right(card.format("qualifiedCardinality")),
                         ["and", ["min", 2, r, c], ["max", 2, r, c]])
        for body in ("<owl:hasSelf>false</owl:hasSelf>",
                     "<owl:maxQualifiedCardinality>2</owl:maxQualifiedCardinality>",
                     "<owl:maxCardinality>2</owl:maxCardinality><owl:onClass rdf:resource='#C'/>"):
            with self.subTest(body=body), self.assertRaises(Unsupported):
                owl.problem(restriction(body))
        union = graph("""<owl:Class rdf:ID="A"><owl:disjointUnionOf rdf:parseType="Collection">
          <owl:Class rdf:ID="B"/><owl:Class rdf:ID="C"/></owl:disjointUnionOf></owl:Class>""")
        self.assertEqual(len(owl.problem(union)["premises"]), 3)

    def test_negative_assertion(self):
        body = """<owl:NegativePropertyAssertion>
          <owl:sourceIndividual rdf:resource="#a"/><owl:assertionProperty rdf:resource="#r"/>
          {}</owl:NegativePropertyAssertion>"""
        ok = graph(body.format('<owl:targetIndividual rdf:resource="#b"/>'))
        self.assertEqual(owl.problem(ok)["premises"], [["sub", ["nom", BASE + "#a"],
            ["neg", ["ex", BASE + "#r", ["nom", BASE + "#b"]]]]])
        with self.assertRaises(Unsupported):
            owl.problem(graph(body.format("<owl:targetValue>1</owl:targetValue>")))

    def test_annotated_axiom(self):
        body = """<owl:Class rdf:ID="A">{}</owl:Class><owl:Axiom>
          <owl:annotatedSource rdf:resource="#A"/><owl:annotatedTarget rdf:resource="#B"/>
          <owl:annotatedProperty rdf:resource="{}subClassOf"/><rdfs:comment>x</rdfs:comment>
          </owl:Axiom>"""
        main = '<rdfs:subClassOf rdf:resource="#B"/>'
        self.assertEqual(len(owl.problem(graph(body.format(main, RDFS)))["premises"]), 1)
        # Without the main triple the reification still states the axiom (some writers copy
        # its blank nodes instead of repeating it).
        self.assertEqual(owl.problem(graph(body.format("", RDFS))),
                         owl.problem(graph(body.format(main, RDFS))))
        with self.assertRaises(Unsupported):  # other content on the reification
            owl.problem(graph(body.format(main, RDFS).replace(
                "</owl:Axiom>", '<owl:sameAs rdf:resource="#X"/></owl:Axiom>')))

    def test_top_and_bottom_property(self):
        def answer(c):
            task = {"premises": [["sub", ["nom", "urn:a"], c]]}
            task["premises"] += owl.builtins(task["premises"])
            task["conclusions"] = None
            return subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                                  text=True, capture_output=True, check=True, timeout=10).stdout.strip()
        top, bottom = OWL + "topObjectProperty", OWL + "bottomObjectProperty"
        self.assertEqual(answer(["neg", ["ex", top, ["nom", "urn:b"]]]), "false\tproof")
        self.assertEqual(answer(["ex", bottom, ["top"]]), "false\tproof")
        self.assertEqual(answer(["ex", top, ["neg", ["nom", "urn:a"]]]), "true\tmodel")

    def test_standalone_expression(self):
        # EquivalentClasses(C) with one class: true, in OWL 1 and in OWL 2, premise or conclusion
        lone = graph('<owl:Restriction><owl:onProperty rdf:resource="#p"/><owl:minCardinality '
                     'rdf:datatype="http://www.w3.org/2001/XMLSchema#int">1</owl:minCardinality>'
                     '</owl:Restriction><owl:ObjectProperty rdf:ID="p"/>')
        for owl2 in (False, True):
            task = owl.problem(lone, lone, owl2=owl2)
            self.assertEqual(task["conclusions"], [])

    def test_unsupported(self):
        # An ontology header in a conclusion claims, in OWL 1, that the premises have one too;
        # in OWL 2 it claims nothing.
        header = graph('<owl:Ontology rdf:about=""><owl:versionInfo>1</owl:versionInfo></owl:Ontology>')
        self.assertEqual(owl.problem([], header, owl2=True)["conclusions"], [])
        self.assertEqual(owl.problem([], header)["conclusions"], [["sub", ["top"], ["bot"]]])
        self.assertEqual(owl.problem(header, header)["conclusions"], [])
        for source in ['<owl:Class rdf:ID="C"><owl:hasKey rdf:resource="#x"/></owl:Class>',
                       '<owl:Class rdf:ID="A"><rdfs:comment>note</rdfs:comment></owl:Class>']:
            with self.subTest(source=source), self.assertRaises(Unsupported):
                owl.problem([], graph(source))
        with self.assertRaises(Unsupported):
            graph('<rdf:Description rdf:ID="x" rdf:about="#y"/>')
        with self.assertRaisesRegex(Unsupported, "cyclic"):
            owl.problem([("A", OWL + "oneOf", "_:b"), ("_:b", RDF + "first", "a"),
                         ("_:b", RDF + "rest", "_:b")])

    def test_owl2_reading(self):
        note = [("ap", TYPE, OWL + "AnnotationProperty"), ("a", "ap", "b")]
        self.assertEqual(owl.problem([], note, owl2=True)["conclusions"], [])
        with self.assertRaisesRegex(Unsupported, "annotation"):
            owl.problem([], note)
        loose = [("_:x", TYPE, OWL + "Class"), ("_:x", OWL + "complementOf", "C")]
        self.assertEqual(owl.problem(loose, owl2=True)["premises"], [])
        self.assertEqual(owl.problem(loose)["premises"], [])  # also in OWL 1 (v0.26)
        with self.assertRaises(Unsupported):
            owl.problem(loose + [("_:x", OWL + "unionOf", RDF + "nil")], owl2=True)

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

    def test_anonymous_conclusions(self):
        some = [("_:x", TYPE, "C"), ("_:x", "r", "b")]
        self.check([], [("_:x", TYPE, OWL + "Thing")], "true proof")
        self.check([("a", TYPE, "C"), ("a", "r", "b")], some, "true proof")
        self.check([("a", TYPE, "C"), ("c", "r", "b")], some, "false countermodel")
        with self.assertRaisesRegex(Unsupported, "shared"):
            owl.problem([], [("a", "r", "_:x"), ("b", "r", "_:x")])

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
        big = [("A", RDFS + "subClassOf", "_:r"), ("_:r", OWL + "onProperty", "r"),
               ("_:r", OWL + "minCardinality", Literal("60000", XSD + "integer"))]
        # A can be empty: the search without large numbers finds that model, checked (v0.27)
        self.check(big, None, "true model")
        # An instance of A needs 60,000 successors: beyond the budget
        self.check(big + [("a", TYPE, "A")], None, "unknown none")


if __name__ == "__main__":
    unittest.main()

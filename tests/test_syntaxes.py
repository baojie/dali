"""Turtle, N-Triples, OWL/XML and Manchester readers against the same small ontologies."""
import unittest

import functional
import manchester
import owl
import owlxml
import rdfxml
import syntax
import turtle
from rdfxml import OWL, TYPE, XSD, Literal, Unsupported

FS = """Prefix(:=<urn:test:>)
Ontology(<urn:test:o>
  Declaration(Class(:A)) Declaration(Class(:B)) Declaration(ObjectProperty(:r))
  Declaration(DataProperty(:d)) Declaration(NamedIndividual(:a))
  SubClassOf(Annotation(rdfs:comment "a note") :A ObjectSomeValuesFrom(ObjectInverseOf(:r)
    ObjectIntersectionOf(:B ObjectComplementOf(ObjectOneOf(:a)))))
  SubClassOf(ObjectMinCardinality(2 :r :B) DataAllValuesFrom(:d DatatypeRestriction(xsd:integer
    xsd:minInclusive "1"^^xsd:integer)))
  EquivalentClasses(:B ObjectUnionOf(:A ObjectHasSelf(:r)))
  SubObjectPropertyOf(ObjectPropertyChain(:r :r) :r)
  ClassAssertion(:A :a) DataPropertyAssertion(:d :a "5"^^xsd:integer)
  NegativeObjectPropertyAssertion(:r :a :a)
  FunctionalDataProperty(:d)
  HasKey(:A (:r) (:d))
)"""

TTL = """@prefix : <urn:test:> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
:A a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :r ;
    owl:someValuesFrom [ owl:intersectionOf ( :B [ owl:complementOf :C ] ) ] ] .
:r a owl:ObjectProperty, owl:TransitiveProperty .
:a a :A ; :d 5, "x"@en, 1.5, true .
"""


class Syntaxes(unittest.TestCase):
    def test_turtle_terms(self):
        triples = turtle.read(TTL, "urn:base")
        self.assertIn(("urn:test:a", "urn:test:d", Literal("5", XSD + "integer")), triples)
        self.assertIn(("urn:test:a", "urn:test:d", Literal("x", lang="en")), triples)
        self.assertIn(("urn:test:a", "urn:test:d", Literal("1.5", XSD + "decimal")), triples)
        self.assertIn(("urn:test:a", "urn:test:d", Literal("true", XSD + "boolean")), triples)
        self.assertIn(("urn:test:r", TYPE, OWL + "TransitiveProperty"), triples)
        self.assertEqual(turtle.read(turtle.write(triples), "urn:base"), triples)

    def test_turtle_and_rdfxml_agree(self):
        triples = turtle.read(TTL, "urn:base")
        again = rdfxml.read(rdfxml.write(triples), "urn:base")
        self.assertEqual(owl.problem(triples), owl.problem(again))

    def test_ntriples_is_strict(self):
        good = '<urn:s> <urn:p> "v"^^<urn:t> .\n_:x <urn:p> <urn:o> .\n'
        self.assertEqual(len(turtle.read(good, "urn:b", ntriples=True)), 2)
        for bad in ("<urn:s> <urn:p> 5 .", "@prefix a: <urn:a> .", "<s> <urn:p> <urn:o> .",
                    '<urn:s> <urn:p> "v"^^<t> .', "<urn:s> <urn:p> <urn:o>"):
            with self.subTest(bad=bad), self.assertRaises(Unsupported):
                turtle.read(bad, "urn:b", ntriples=True)

    def test_turtle_rejects(self):
        for bad in ('<urn:s> <urn:p> "a\\zb" .', "p.: <urn:x> .", "<urn:s> <urn:p> .",
                    "@prefix : <urn:x> . :s :p :o", '<urn:s> <urn:p> "\\udfff" .'):
            with self.subTest(bad=bad), self.assertRaises(Unsupported):
                turtle.read(bad, "urn:b")

    def test_iri_resolution(self):
        base = "http://a/b/c/d;p?q"
        for ref, want in (("g", "http://a/b/c/g"), ("../g", "http://a/b/g"), ("#s", base + "#s"),
                          ("//g", "http://g"), ("../../../g", "http://a/g"), ("", base),
                          ("#", base + "#"), (".", "http://a/b/c/"), ("?y", "http://a/b/c/d;p?y")):
            with self.subTest(ref=ref):
                self.assertEqual(rdfxml.resolve(base, ref), want)

    def test_owlxml_and_manchester_round_trip(self):
        parsed = functional.parse(FS)
        task = functional.problem(FS)
        for module in (owlxml, manchester):
            with self.subTest(module=module.__name__):
                text = module.write(parsed)
                again = module.read(text.encode() if module is owlxml else text)
                self.assertEqual(functional.problem(functional.write(again)), task)

    def test_manchester_by_hand(self):
        text = """Prefix: : <urn:test:>
        Ontology: <urn:test:o>
        DataProperty: d
        ObjectProperty: r
            Characteristics: Transitive, Functional
            SubPropertyChain: r o inverse (r)
        Class: A
            SubClassOf: r some (B and not {a, b}), d some xsd:integer[>= 1, < 10],
                r min 2 B, r Self
            EquivalentTo: B or (r value a)
        Individual: a
            Types: A
            Facts: r b, d 5, not r a
        DisjointClasses: A, B
        """
        task = functional.problem(functional.write(manchester.read(text)))
        premises = task["premises"]
        self.assertIn(["trans", "urn:test:r"], premises)
        self.assertIn(["sub", ["nom", "urn:test:a"], ["neg", ["ex", "urn:test:r", ["nom", "urn:test:a"]]]],
                      premises)

    def test_owlapi_relative_iris(self):
        doc = b"""<?xml version="1.0"?>
        <Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://www.w3.org/2002/07/owl#">
          <ClassAssertion><Class IRI="Thing"/><NamedIndividual IRI="http://e/a"/></ClassAssertion>
        </Ontology>"""
        _, entries = owlxml.read(doc)
        self.assertEqual(entries, [("ClassAssertion", ["<" + OWL + "Thing>", "<http://e/a>"])])

    def test_sniff(self):
        self.assertEqual(syntax.sniff(TTL.encode()), "turtle")
        self.assertEqual(syntax.sniff(b"<urn:s> <urn:p> <urn:o> ."), "turtle")
        self.assertEqual(syntax.sniff(FS.encode()), "functional")
        self.assertEqual(syntax.sniff(b"Prefix: : <urn:x>\nClass: A"), "manchester")
        self.assertEqual(syntax.sniff(owlxml.write(functional.parse(FS)).encode()), "owlxml")
        self.assertEqual(syntax.sniff(rdfxml.write(turtle.read(TTL, "urn:b"))), "rdfxml")
        typed = (b'<owl:Ontology xmlns:owl="http://www.w3.org/2002/07/owl#" '
                 b'xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"><rdfs:comment>x</rdfs:comment></owl:Ontology>')
        self.assertEqual(syntax.sniff(typed), "rdfxml")

    def test_conclusion_with_anonymous_individual(self):
        task = functional.problem("Prefix(:=<urn:test:>) Ontology(ObjectPropertyAssertion(:r :a :b))",
                                  "Prefix(:=<urn:test:>) Ontology(ObjectPropertyAssertion(:r :a _:x)"
                                  " ClassAssertion(:B _:x))")
        self.assertEqual(task["conclusions"], [
            ["sub", ["nom", "urn:test:a"], ["ex", "urn:test:r", ["atom", "urn:test:B"]]]])

    def test_imports_are_merged(self):
        main = functional.parse("Prefix(:=<urn:test:>) Ontology(<urn:m> Import(<urn:i>) SubClassOf(:A :B))")
        imported = functional.parse("Prefix(:=<urn:test:>) Ontology(<urn:i> SubClassOf(:B :C))")
        merged = functional.merge([main], lambda iri: imported)
        task = functional.problem(functional.write(merged))
        self.assertEqual(len(task["premises"]), 2)


if __name__ == "__main__":
    unittest.main()

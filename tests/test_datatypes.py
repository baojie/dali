import json
import owl
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1] / "scripts"))
import datatypes
import functional
from rdfxml import OWL, RDF, XSD, Unsupported

PREFIX = "Prefix(:=<urn:>) Ontology("


def answer(kb, goal=None):
    task = functional.problem(PREFIX + kb + ")", None if goal is None else PREFIX + goal + ")")
    proc = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                          text=True, capture_output=True, check=True, timeout=20)
    return proc.stdout.strip().split("\t")[0]


class Literals(unittest.TestCase):
    def test_values(self):
        lit = lambda s, t, l="": datatypes.literal(s, XSD + t if t else "", l)
        self.assertEqual(lit(" +007 ", "int"), lit("7.0", "decimal"))
        self.assertEqual(datatypes.literal("2/4", OWL + "rational"), lit("0.5", "decimal"))
        self.assertEqual(lit("1", "boolean"), lit("true", "boolean"))
        self.assertNotEqual(lit("1", "float"), lit("1", "double"))
        self.assertNotEqual(lit("0", "float"), lit("-0", "float"))
        self.assertEqual(datatypes.literal("a@EN", RDF + "PlainLiteral"), lit("a", "", "en"))
        self.assertEqual(lit("a", "string"), lit("a", ""))

    def test_times(self):
        lit = lambda s: datatypes.literal(s, XSD + "dateTime")
        a, b = lit("2000-01-01T12:00:00Z"), lit("2000-01-01T13:00:00+01:00")
        self.assertEqual(a[:3], b[:3])
        self.assertNotEqual(a, b)
        self.assertEqual(lit("1999-12-31T24:00:00"), lit("2000-01-01T00:00:00.000"))

    def test_xml(self):
        lit = lambda s: datatypes.literal(s, RDF + "XMLLiteral")
        self.assertEqual(lit('<b x="1" y="2"/>'), lit("<b y='2' x='1'></b>"))
        self.assertNotEqual(lit("<b/>"), lit("<b> </b>"))
        with self.assertRaises(Unsupported):
            lit("<b>")

    def test_patterns(self):
        self.assertEqual(datatypes.strings("a(b|cd?)"), ["ab", "ac", "acd"])
        for text in ["a*", "[ab]", "a.b", "(a", "a)", "a{2}", r"\d"]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                datatypes.strings(text)

    def test_float_order(self):
        xs = ["-INF", "-1.5e3", "-1e-45", "-0", "0", "1e-45", "1", "1.5", "INF"]
        ranks = [datatypes.literal(x, XSD + "float")[2] for x in xs]
        self.assertEqual(ranks, sorted(set(ranks)))
        self.assertEqual(ranks[5], 1)

    def test_rejected(self):
        for text, kind in [("300", "byte"), ("-1", "unsignedInt"), ("1.5", "int"), ("yes", "boolean"),
                           ("abc", "decimal"), ("2000-01-01", "date"),
                           ("2001-02-29T00:00:00Z", "dateTime"), ("2000-01-01T00:00:00", "dateTimeStamp"),
                           ("2000-01-01T00:00:00+15:00", "dateTime")]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                datatypes.literal(text, XSD + kind)
        with self.assertRaises(Unsupported):
            datatypes.datatype(XSD + "duration")
        with self.assertRaises(Unsupported):
            datatypes.restriction(OWL + "real", [(XSD + "minInclusive", ["num", 1, 1])])
        for text, kind in [("1.5", "decimal"), ("-1", "integer"), ("1", "float"), ("true", "boolean")]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                datatypes.cardinality(text, XSD + kind)
        self.assertEqual(datatypes.cardinality("3.0", XSD + "decimal"), 3)
        with self.assertRaises(Unsupported):
            datatypes.restriction(XSD + "string", [(XSD + "pattern", ["text", "a*", ""])])


class Reasoning(unittest.TestCase):
    def check(self, cases):
        for expected, kb, *goal in cases:
            with self.subTest(kb=kb, goal=goal):
                self.assertEqual(answer(kb, *goal), expected)

    def test_ranges(self):
        some = "ClassAssertion(DataSomeValuesFrom(:p {}) :a)".format
        self.check([
            ("false", some("DataIntersectionOf(xsd:string xsd:integer)")),
            ("false", some("DataIntersectionOf(xsd:nonNegativeInteger xsd:negativeInteger)")),
            ("false", some("DataIntersectionOf(xsd:integer DataComplementOf(xsd:decimal))")),
            ("true", some("DataIntersectionOf(xsd:decimal DataComplementOf(xsd:integer))")),
            ("true", some("DataIntersectionOf(owl:rational DataComplementOf(xsd:decimal))")),
            ("false", some('DatatypeRestriction(xsd:integer xsd:minExclusive "1"^^xsd:int xsd:maxExclusive "2"^^xsd:int)')),
            ("true", some('DatatypeRestriction(xsd:decimal xsd:minExclusive "1"^^xsd:int xsd:maxExclusive "2"^^xsd:int)')),
            ("false", some('DatatypeRestriction(xsd:float xsd:minExclusive "0.0"^^xsd:float xsd:maxExclusive "1.401298464324817e-45"^^xsd:float)')),
            ("true", some('DatatypeRestriction(xsd:float xsd:minInclusive "0"^^xsd:float xsd:maxInclusive "-0"^^xsd:float)')),
            ("true", some("DataComplementOf(xsd:integer)")),
            ("true", some("DataIntersectionOf(owl:real DataComplementOf(owl:rational))")),
            ("false", some('DataIntersectionOf(owl:real DataOneOf("-INF"^^xsd:float))')),
        ])

    def test_time_ranges(self):
        def some(*facets):
            pairs = " ".join(f'xsd:{f} "{t}"^^xsd:dateTime' for f, t in facets)
            return f"ClassAssertion(DataSomeValuesFrom(:p DatatypeRestriction(xsd:dateTime {pairs})) :a)"
        noon, one = "2000-01-01T12:00:00Z", "2000-01-01T13:00:00Z"
        exact = [("minInclusive", noon), ("maxInclusive", noon)]
        self.check([
            ("true", some(("minExclusive", noon), ("maxExclusive", one))),
            ("false", some(("minInclusive", one), ("maxInclusive", noon))),
            ("false", some(("minExclusive", noon), ("maxInclusive", noon))),
            ("true", some(*exact)),
            # Every such value has a time zone: without one the order is not determined.
            ("false", some(*exact) + "DataPropertyRange(:p DataComplementOf(xsd:dateTimeStamp))"),
            ("true", some(*exact).replace("SomeValuesFrom(", "MinCardinality(3 ")),
        ])

    def test_counting(self):
        self.check([
            ("true", "ClassAssertion(DataMinCardinality(2 :p xsd:boolean) :a)"),
            ("false", "ClassAssertion(DataMinCardinality(3 :p xsd:boolean) :a)"),
            ("false", 'ClassAssertion(DataMinCardinality(3 :p DataOneOf("1"^^xsd:int "1.0"^^xsd:decimal "b")) :a)'),
            ("true", "ClassAssertion(DataMinCardinality(5 :p xsd:byte) :a)"),
            ("false", 'FunctionalDataProperty(:p) DataPropertyAssertion(:p :a "1") DataPropertyAssertion(:p :a "2")'),
            ("true", 'FunctionalDataProperty(:p) DataPropertyAssertion(:p :a "1"^^xsd:int) DataPropertyAssertion(:p :a "1.0"^^xsd:decimal)'),
        ])

    def test_roles(self):
        one = 'DataPropertyAssertion(:p :a "1") DataPropertyAssertion(:q :a "1") '
        self.check([
            ("false", one + "DisjointDataProperties(:p :q)"),
            ("true", one.replace('q :a "1"', 'q :a "2"') + "DisjointDataProperties(:p :q)"),
            ("false", one + 'NegativeDataPropertyAssertion(:p :a "1")'),
            ("true", "SubDataPropertyOf(:p :q)", "SubDataPropertyOf(:p :q)"),
            ("false", "SubDataPropertyOf(:p :q)", "SubDataPropertyOf(:q :p)"),
        ])

    def test_trivial_parts_are_dropped(self):
        a, top, bot = ["atom", "A"], ["top"], ["bot"]
        for c, expected in [
            (["and", ["min", 0, "r"], a], a), (["or", bot, a], a), (["or", a, top], top),
            (["and", a, bot], bot), (["neg", ["min", 0, "r", a]], bot), (["neg", bot], top),
            (["all", "r", ["or", top, a]], top), (["ex", "r", ["and", top, a]], ["ex", "r", a]),
            (["max", 0, "r", ["and", a, top]], ["max", 0, "r", a]), (["max", 0, "r"], ["max", 0, "r"]),
            (["ex", "r", bot], ["ex", "r", bot]), (["nom", "a"], ["nom", "a"]),
        ]:
            self.assertEqual(owl.simplify(c), expected)

    def test_definitions_with_data(self):
        self.check([
            ("true", "EquivalentClasses(:A DataHasValue(:p \"1\")) DataPropertyAssertion(:p :a \"1\")",
             "ClassAssertion(:A :a)"),
            ("false", "EquivalentClasses(:A DataSomeValuesFrom(:p rdfs:Literal))", "SubClassOf(owl:Thing :A)"),
            ("true", "EquivalentClasses(:A DataMaxCardinality(0 :p))",
             "SubClassOf(ObjectComplementOf(:A) DataSomeValuesFrom(:p rdfs:Literal))"),
        ])

    def test_objects_and_values_are_separate(self):
        self.check([
            # The object domain has one element; data values do not count.
            ("true", 'SubClassOf(owl:Thing ObjectOneOf(:a)) DataPropertyAssertion(:p :a "1")'),
            ("true", 'SubClassOf(owl:Thing :B) DataPropertyAssertion(:p :b "1")', "SubClassOf(:A :B)"),
            ("true", 'SubClassOf(owl:Thing ObjectOneOf(:a)) ObjectPropertyAssertion(:s :a :a) '
                     'DataPropertyAssertion(:p :a "1")', "SubObjectPropertyOf(:r :s)"),
            ("true", 'DataPropertyAssertion(:p :a "1")', "ClassAssertion(DataSomeValuesFrom(:p rdfs:Literal) :a)"),
        ])


if __name__ == "__main__":
    unittest.main()

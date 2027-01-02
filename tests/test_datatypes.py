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
    def test_top_data_superproperty(self):
        ax = "SubDataPropertyOf(:p owl:topDataProperty)"
        self.assertEqual(functional.problem(PREFIX + ax + ")", PREFIX + ax + ")"),
                         {"premises": [], "conclusions": []})
        self.assertEqual(answer("", ax), "true")
        self.assertEqual(answer(ax, "SubDataPropertyOf(:p :q)"), "false")
        with self.assertRaises(Unsupported):
            functional.problem(PREFIX + "SubDataPropertyOf(owl:topDataProperty :p))")
        with self.assertRaises(Unsupported):
            functional.problem(PREFIX + "FunctionalDataProperty(owl:topDataProperty))")

    def test_rdf_definition_in_goal(self):
        from rdfxml import TYPE, RDFS
        kb = [("urn:D", TYPE, RDFS + "Datatype"),
              ("urn:D", OWL + "equivalentClass", "_:c"),
              ("_:c", OWL + "datatypeComplementOf", XSD + "integer"),
              ("urn:p", TYPE, OWL + "DatatypeProperty")]
        goal = [("urn:p", RDFS + "range", "urn:D")]
        task = owl.problem(kb, goal, owl2=True)
        self.assertIn(["all", "urn:p", datatypes.complement(["data", "int"])],
                      [a[2] for a in task["conclusions"]])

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
        import xsdregex as rx
        for pattern, yes, no in [
                ("a(b|cd?)", ["ab", "ac", "acd"], ["a", "acdd"]),
                ("[a-z]{2,3}(-[A-Z0-9]+)?", ["ab", "abc-X1"], ["abcd", "a-", "ab-"]),
                (r"\i\c*", ["x1", "_a.b"], ["1x", ""]),
                (r"[\p{L}-[a-z]]+", ["ABC", "Ωé"], ["aB"]),
                (r"[^abc]\d", ["d1", "z٣"], ["a1", "dd"]),
                ("a-b^c", ["a-b^c"], ["ab"])]:
            tree = rx.parse(pattern)
            for s in yes + no:
                with self.subTest(pattern=pattern, s=s):
                    self.assertEqual(rx.matches(tree, s), s in yes)
        for text in ["(a", "a)", "a{2,1}", "[a", r"\q", "a**"]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                rx.parse(text)

    def test_string_types(self):
        lit = datatypes.literal
        self.assertEqual(lit("  a \t b ", XSD + "token"), ["text", "a b", ""])
        self.assertEqual(lit("a\tb", XSD + "normalizedString"), ["text", "a b", ""])
        self.assertEqual(lit("en-US", XSD + "language"), ["text", "en-US", ""])
        for text, dt in [("1a", "NCName"), ("a:b", "NCName"), ("a b", "NMTOKEN"), ("toolongtag", "language")]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                lit(text, XSD + dt)
        self.assertEqual(lit("0FB7", XSD + "hexBinary"), lit("D7c=", XSD + "base64Binary")[:1] + ["hexBinary", 257 + 0x0FB7])
        with self.assertRaises(Unsupported):
            lit("0FB", XSD + "hexBinary")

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
            datatypes.restriction(OWL + "real", [(XSD + "minInclusive", ["text", "1", ""])])
        for text, kind in [("1.5", "decimal"), ("-1", "integer"), ("1", "float"), ("true", "boolean")]:
            with self.subTest(text=text), self.assertRaises(Unsupported):
                datatypes.cardinality(text, XSD + kind)
        self.assertEqual(datatypes.cardinality("3.0", XSD + "decimal"), 3)
        with self.assertRaises(Unsupported):  # langRange applies to rdf:PlainLiteral only
            datatypes.restriction(XSD + "string", [(RDF + "langRange", ["text", "en", ""])])


class Reasoning(unittest.TestCase):
    def check(self, cases):
        for expected, kb, *goal in cases:
            with self.subTest(kb=kb, goal=goal):
                self.assertEqual(answer(kb, *goal), expected)

    def test_real_cuts(self):
        def interval(a, b):
            return (f'DatatypeRestriction(owl:real xsd:minInclusive "{a}"^^xsd:int '
                    f'xsd:maxInclusive "{b}"^^xsd:int)')

        def some(c):
            return f'ClassAssertion(DataSomeValuesFrom(:p {c}) :a)'

        def irrational(c):
            return f'DataIntersectionOf({c} DataComplementOf(owl:rational))'

        self.check([
            ("false", some(irrational(interval(1, 1)))),
            ("true", some(interval(1, 1))),
            ("true", some(irrational(interval(1, 2)))),
            ("false", some(interval(2, 1))),
            ("true", some(irrational(interval(1, 2))), some(interval(0, 3))),
            ("false", some(irrational(interval(1, 2))), some(interval(2, 3))),
            ("false", some('DatatypeRestriction(owl:real xsd:minExclusive "1"^^xsd:int '
                           'xsd:maxInclusive "1"^^xsd:int)')),
            ("true", 'ClassAssertion(DataMinCardinality(3 :p ' + irrational(interval(1, 2)) + ') :a)'),
        ])

    def test_quoted_tilde(self):
        self.assertEqual(datatypes.rx.parse(r"\~"), datatypes.rx.parse("~"))
        with self.assertRaises(Unsupported):
            datatypes.rx.parse(r"\q")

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

    def test_text_ranges(self):
        some = "ClassAssertion(DataSomeValuesFrom(:p {}) :a)".format
        r = 'DatatypeRestriction(xsd:string xsd:{} "{}"^^xsd:{})'.format
        self.check([
            ("true", some(r("pattern", "[a-c]{2}x", "string"))),
            ("false", some(f'DataIntersectionOf({r("pattern", "a+", "string")} {r("pattern", "b+", "string")})')),
            ("false", some(f'DataIntersectionOf({r("length", 3, "int")} {r("pattern", "a{1,2}", "string")})')),
            ("true", some(f'DataIntersectionOf({r("minLength", 2, "int")} {r("maxLength", 2, "int")})')),
            ("false", some("DataIntersectionOf(xsd:NCName DataComplementOf(xsd:Name))")),
            ("true", some("DataIntersectionOf(xsd:Name DataComplementOf(xsd:NCName))")),
            ("false", some('DataIntersectionOf(xsd:token DataOneOf(" a"))')),
            ("true", some('DataIntersectionOf(xsd:token DataOneOf("a b"))')),
            ("false", some('DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en") ')
             + 'DataPropertyRange(:p xsd:string)'),
            ("true", some('DataIntersectionOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en") '
                          'DataOneOf("x"@en-GB))')),
            ("false", some('DataIntersectionOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en") '
                           'DataOneOf("x"@eng))')),
            ("false", some("DataIntersectionOf(xsd:hexBinary xsd:base64Binary)")),
            ("true", "ClassAssertion(DataMinCardinality(3 :p "
             'DatatypeRestriction(xsd:hexBinary xsd:maxLength "1"^^xsd:int)) :a)'),
            ("false", "ClassAssertion(DataMinCardinality(2 :p "
             'DatatypeRestriction(xsd:hexBinary xsd:maxLength "0"^^xsd:int)) :a)'),
            ("true", some("DataIntersectionOf(xsd:anyURI DataComplementOf(xsd:hexBinary))")),
        ])
        self.check([  # a definition in the premises, used in the conclusion
            ("true", 'DatatypeDefinition(:D DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:int)) '
             'DataPropertyAssertion(:p :a "7"^^xsd:int)', "ClassAssertion(DataSomeValuesFrom(:p :D) :a)"),
            ("false", 'DatatypeDefinition(:D DatatypeRestriction(xsd:integer xsd:minInclusive "5"^^xsd:int)) '
             'DataPropertyAssertion(:p :a "3"^^xsd:int)', "ClassAssertion(DataSomeValuesFrom(:p :D) :a)"),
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
            # Counting without successors (v0.26), also above the 255 successors the search makes
            ("false", "ClassAssertion(DataMinCardinality(257 :p xsd:unsignedByte) :a)"),
            ("false", "DataPropertyRange(:p xsd:boolean) ClassAssertion(DataMinCardinality(3 :p rdfs:Literal) :a)"),
            ("false", 'ClassAssertion(DataMinCardinality(20 :p DatatypeRestriction(xsd:integer '
             'xsd:minInclusive "1"^^xsd:int xsd:maxInclusive "19"^^xsd:int)) :a)'),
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

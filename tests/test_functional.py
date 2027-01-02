"""Exercise the object fragment without downloading the OWL 2 corpus."""
import unittest
import functional
from rdfxml import Unsupported

PREFIX = "Prefix(:=<urn:test:>) "


class Functional(unittest.TestCase):
    def test_definition_scope(self):
        kb = PREFIX + """Ontology(
          DatatypeDefinition(:A DataUnionOf(:B xsd:int))
          DatatypeDefinition(:B DataComplementOf(xsd:int)))"""
        goal = "Ontology(DataPropertyRange(<urn:test:p> <urn:test:A>))"
        self.assertEqual(functional.problem(kb, goal),
                         functional.problem(kb, PREFIX + "Ontology(DataPropertyRange(:p :A))"))
        for expr in ["DataComplementOf(:A)", "DataUnionOf(:A xsd:int)"]:
            with self.assertRaisesRegex(Unsupported, "cyclic"):
                functional.problem(PREFIX + "Ontology(DatatypeDefinition(:A " + expr + "))")

    def test_object_restriction(self):
        self.assertEqual(functional.problem(PREFIX + """
          Ontology( Declaration(Class(:A))
            SubClassOf( :A ObjectSomeValuesFrom(:r ObjectComplementOf(:B)) )
          )""")["premises"], [
            ["sub", ["atom", "urn:test:A"],
             ["ex", "urn:test:r", ["neg", ["atom", "urn:test:B"]]]]])

    def test_inverse_goal(self):
        task = functional.problem("Ontology()", PREFIX + """
          Ontology(ObjectPropertyAssertion(ObjectInverseOf(:r) :b :a))""")
        self.assertEqual(task["premises"], [["inv", "urn:test:r", "inverse urn:test:r"]])
        self.assertEqual(task["conclusions"][0][2],
                         ["ex", "inverse urn:test:r", ["nom", "urn:test:a"]])

    def test_disjoint(self):
        task = functional.problem(PREFIX + "Ontology(DisjointClasses(:A :B :C))")
        self.assertEqual(len(task["premises"]), 3)
        self.assertTrue(all(p[2][0] == "neg" for p in task["premises"]))

    def test_chain(self):
        task = functional.problem(PREFIX + """Ontology(SubObjectPropertyOf(
          Annotation(:note "x") ObjectPropertyChain(:q ObjectInverseOf(:r)) :p))""")
        self.assertEqual(task["premises"], [
            ["chain", ["urn:test:q", "inverse urn:test:r"], "urn:test:p"],
            ["inv", "urn:test:r", "inverse urn:test:r"]])

    def test_role_axioms(self):
        task = functional.problem(PREFIX + """Ontology(ReflexiveObjectProperty(:r)
          DisjointObjectProperties(:r :s) AsymmetricObjectProperty(:s)
          SubClassOf(ObjectHasSelf(:r) ObjectMaxCardinality(2 :r :C))
          DisjointUnion(:C :A :B))""")
        r, s = "urn:test:r", "urn:test:s"
        self.assertEqual(task["premises"][:4], [
            ["sub", ["top"], ["self", r]], ["disj", r, s], ["disj", s, "inverse " + s],
            ["sub", ["self", r], ["max", 2, r, ["atom", "urn:test:C"]]]])
        self.assertEqual(len(task["premises"]), 8)

    def test_no_silent_omissions(self):
        for doc in ("Ontology(HasKey(:A () ()))",
                    "Ontology(SubObjectPropertyOf(ObjectPropertyChain(:a) :c))",
                    "Ontology(HasKey(:A (:r)))",
                    "Ontology(Import(<urn:x>))", "Ontology(SubClassOf(:A :B)",
                    "Ontology(Unknown(:x))", "Ontology() other"):
            with self.subTest(doc=doc), self.assertRaises(Unsupported):
                functional.problem(PREFIX + doc)


if __name__ == "__main__":
    unittest.main()

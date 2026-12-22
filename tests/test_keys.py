import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1] / "scripts"))
sys.path.insert(0, str(Path(__file__).parent))
import owl
from rdfxml import OWL, RDF, TYPE, Unsupported
from test_datatypes import answer

SSN = 'HasKey(:P () (:ssn)) ClassAssertion(:P :a) DataPropertyAssertion(:ssn :a "1") '
SAME = "SameIndividual(:a :b)"


class Keys(unittest.TestCase):
    def check(self, cases):
        for expected, kb, *goal in cases:
            with self.subTest(kb=kb, goal=goal):
                self.assertEqual(answer(kb, *goal), expected)

    def test_data_key(self):
        b = 'DataPropertyAssertion(:ssn :b "{}") '.format
        self.check([
            ("true", SSN + b(1) + "ClassAssertion(:P :b)", SAME),
            ("false", SSN + b(2) + "ClassAssertion(:P :b)", SAME),
            # b is not known to be in the class
            ("false", SSN + b(1), SAME),
            ("false", SSN + b(1) + "ClassAssertion(:P :b) DifferentIndividuals(:a :b)"),
        ])

    def test_object_key(self):
        kb = ("HasKey(owl:Thing (:r) ()) ObjectPropertyAssertion(:r :a :c) "
              "ObjectPropertyAssertion(:r :b {}) DifferentIndividuals(:a :c) DifferentIndividuals(:b :c)").format
        self.check([("true", kb(":c"), SAME), ("false", kb(":d"), SAME)])

    def test_values_must_be_named(self):
        # The shared r-successor of a and b has no name, so the key does not apply.
        kb = ("HasKey(owl:Thing (:r) ()) SubClassOf(ObjectOneOf(:a :b) ObjectSomeValuesFrom(:r :C)) "
              "SubClassOf(:C ObjectAllValuesFrom(:t :D)) DifferentIndividuals(:a :b) "
              "SubClassOf(owl:Thing ObjectMaxCardinality(1 ObjectInverseOf(:u) :C)) "
              "ClassAssertion(ObjectHasValue(:s :a) :a)")
        self.check([("true", kb)])
        shared = ("HasKey(:K (ObjectInverseOf(:r)) ()) ClassAssertion(:K :a) ClassAssertion(:K :b) "
                  "ClassAssertion(ObjectSomeValuesFrom(ObjectInverseOf(:r) ObjectHasValue(:r :b)) :a) ")
        self.check([("true", shared + "DifferentIndividuals(:a :b)"),
                    ("false", shared + "DifferentIndividuals(:a :b) "
                     "SubClassOf(ObjectHasValue(:r :a) ObjectOneOf(:c))")])

    def test_unnamed_members(self):
        self.check([("true", SSN + 'SubClassOf(:Q :P) SubClassOf(:Q DataHasValue(:ssn "1")) '
                     "SubClassOf(:P ObjectComplementOf(ObjectHasSelf(:r))) "
                     "ClassAssertion(ObjectSomeValuesFrom(:r :Q) :a)")])

    def test_all_values_must_agree(self):
        kb = ('HasKey(:P (:r) (:d)) ClassAssertion(:P :a) ClassAssertion(:P :b) '
              'ObjectPropertyAssertion(:r :a :c) ObjectPropertyAssertion(:r :b :c) '
              'DataPropertyAssertion(:d :a "1") DataPropertyAssertion(:d :b "{}")').format
        self.check([("true", kb(1), SAME), ("false", kb(2), SAME)])

    def test_rdf(self):
        key = [("P", OWL + "hasKey", "_:l"), ("_:l", RDF + "first", "r"), ("_:l", RDF + "rest", RDF + "nil")]
        task = owl.problem(key + [("a", "r", "_:x"), ("b", "r", "c")], [("a", OWL + "sameAs", "b")])
        named = {x[1][1] for x in task["premises"] if x[2] == owl.NAMED}
        self.assertEqual(named, {"a", "b", "c"})
        with self.assertRaisesRegex(Unsupported, "key in conclusion"):
            owl.problem([], key)


if __name__ == "__main__":
    unittest.main()

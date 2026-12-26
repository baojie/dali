import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parents[1] / "scripts"))
sys.path.insert(0, str(Path(__file__).parent))
import functional
import owl
from test_datatypes import PREFIX, answer

MANY = " ".join(f":a{i}" for i in range(20))


class Distinct(unittest.TestCase):
    def test_binary_digits(self):
        # 20 members: 5 digits each instead of 190 pairs, and every two members differ in a digit
        noms = [["nom", f"a{i}"] for i in range(20)]
        axioms = owl.distinct(noms)
        self.assertEqual(len(axioms), 100)
        code = {}
        for a, c in axioms:
            code.setdefault(a[1], set()).add(repr(c))
        self.assertEqual(len({frozenset(v) for v in code.values()}), 20)

    def test_few_or_repeated_members_give_pairs(self):
        noms = [["nom", f"a{i}"] for i in range(5)]
        self.assertEqual(len(owl.distinct(noms)), 10)
        repeated = [["nom", f"a{i}"] for i in range(16)] + [["nom", "a0"]]
        self.assertEqual(len(owl.distinct(repeated)), 17 * 16 // 2)

    def test_entailed(self):
        diff = f"DifferentIndividuals({MANY}) "
        self.assertEqual(answer(diff), "true")
        self.assertEqual(answer(diff + "SameIndividual(:a3 :a17)"), "false")
        self.assertEqual(answer(diff + "ObjectPropertyAssertion(:f :b :a3) ObjectPropertyAssertion(:f :b :a17) "
                                "FunctionalObjectProperty(:f)"), "false")
        self.assertEqual(answer(diff, "DifferentIndividuals(:a3 :a17)"), "true")

    def test_fresh_names_not_classified(self):
        task = functional.problem(PREFIX + f"DifferentIndividuals({MANY}) Declaration(Class(:C)))")
        names = {x for p in task["premises"] for x in str(p).split("'") if x.startswith("distinct ")}
        self.assertTrue(names)
        self.assertTrue(all(" " in n for n in names))


if __name__ == "__main__":
    unittest.main()

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import ore

ONT = """Prefix(:=<http://example.org/o#>)
Ontology(<http://example.org/o>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:Lone))
Declaration(Class(:Top))
SubClassOf(:A :B)
SubClassOf(:C ObjectIntersectionOf(:A ObjectComplementOf(:B)))
SubClassOf(owl:Thing :Top)
)
"""


ABOX = """Prefix(:=<http://example.org/o#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Ontology(<http://example.org/o>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
Declaration(ObjectProperty(:r)) Declaration(DataProperty(:age))
SubClassOf(:A ObjectSomeValuesFrom(:r :B))
SubClassOf(:B :C)
SubClassOf(:D DataHasValue(:age "1"^^xsd:integer))
SubClassOf(:D ObjectComplementOf(:C))
ClassAssertion(:A :x) ObjectPropertyAssertion(:r :x :y) ClassAssertion(:C :y)
DataPropertyAssertion(:age :y "1"^^xsd:integer)
%s
)
"""


def run(text):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "o.ofn"
        path.write_text(text)
        task = ore.task(path)
    out = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                         capture_output=True, text=True, check=True).stdout
    return task, ore.parse(out)


class Ore(unittest.TestCase):
    def test_classify_with_abox(self):
        # With a data range in the TBox (hasValue 1) the ABox is not set aside; without it the names
        # are classified against the TBox after one consistency check (KB.not_sub_of_split)
        o = "http://example.org/o#"
        _, (state, sub, unsat, unknown) = run(ABOX % "")
        self.assertEqual((state, unsat, unknown), ("consistent", set(), set()))
        self.assertEqual(sub, {(o + "B", o + "C")})
        plain = "\n".join(l for l in (ABOX % "").splitlines() if ":age" not in l)
        self.assertEqual(run(plain)[1], ("consistent", {(o + "B", o + "C")}, set(), set()))
        _, (state, *_) = run(ABOX % "ClassAssertion(:D :y)")
        self.assertEqual(state, "inconsistent")

    def test_classify(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "o.ofn"
            path.write_text(ONT)
            task = ore.task(path)
        # Declared classes count even when no axiom uses them
        self.assertIn("http://example.org/o#Lone", task["classify"])
        out = subprocess.run([".lake/build/bin/daliowl"], input=json.dumps(task) + "\n",
                             capture_output=True, text=True, check=True).stdout
        state, sub, unsat, unknown = ore.parse(out)
        o = "http://example.org/o#"
        self.assertEqual(state, "consistent")
        self.assertEqual(unsat, {o + "C"})
        self.assertEqual(unknown, set())
        self.assertEqual(sub, {(o + "A", o + "B")} | {(o + x, o + "Top") for x in ("A", "B", "Lone")})

    def test_parse(self):
        self.assertEqual(ore.parse("inconsistent\n")[0], "inconsistent")
        self.assertEqual(ore.parse("sub\ta\tb\nunsat\tc\nunknown\td\n"),
                         ("consistent", {("a", "b")}, {"c"}, {"d"}))


if __name__ == "__main__":
    unittest.main()

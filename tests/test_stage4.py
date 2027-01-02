"""Synthetic cases for the modularity and misc runners."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import unittest
from unittest.mock import patch

from rdfxml import RDF, RDFS, OWL, Unsupported
import stage4


class Runner(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.files = {}

    def write(self, path, inner):
        p = self.root / path
        p.parent.mkdir(exist_ok=True)
        p.write_text(f'<rdf:RDF xmlns:rdf="{RDF}" xmlns:rdfs="{RDFS}" xmlns:owl="{OWL}">'
                     + inner + '</rdf:RDF>')
        self.files[p.resolve().as_uri()] = p
        return p

    def test_observations(self):
        p = self.write("misc/example.owl", '<owl:Class rdf:about="urn:A"/>')
        status, line = stage4.run(p, self.files, 5)
        self.assertEqual(status, "consistent")
        self.assertIn("expected=n/a", line)
        self.assertIn("certificate=model", line)

    def test_pair(self):
        axiom = ('<owl:Class rdf:about="urn:A"><rdfs:subClassOf rdf:resource="urn:B"/>'
                 '</owl:Class>')
        p = self.write("modularity/example.owl", axiom)
        name = "modularity/example-conclusions.owl"
        self.write(name, axiom)
        self.assertEqual(stage4.run(p, self.files, 5)[0], "pass")
        self.write(name, axiom.replace("urn:B", "urn:C"))
        status, line = stage4.run(p, self.files, 5)
        self.assertEqual(status, "wrong")
        self.assertIn("certificate=countermodel", line)
        self.write(name, "")
        with self.assertRaisesRegex(RuntimeError, "empty conclusion"):
            stage4.run(p, self.files, 5)

    def test_negative_expectation(self):
        p = self.write("misc/infiniteChain.owl", '<owl:Class rdf:about="urn:A"/>')
        self.assertEqual(stage4.run(p, self.files, 5)[0], "wrong")
        self.write("misc/infiniteChain.owl",
                   '<owl:NamedIndividual rdf:about="urn:i">'
                   '<rdf:type rdf:resource="' + OWL + 'Nothing"/></owl:NamedIndividual>')
        status, line = stage4.run(p, self.files, 5)
        self.assertEqual(status, "pass")
        self.assertIn("certificate=proof", line)

    @patch("stage4.subprocess.run")
    def test_worker_outcomes(self, worker):
        p = self.write("misc/example.owl", '<owl:Class rdf:about="urn:A"/>')
        worker.return_value.stdout = "true\tproof\n"
        with self.assertRaisesRegex(RuntimeError, "invalid answer"):
            stage4.run(p, self.files, 5)
        worker.side_effect = subprocess.TimeoutExpired("daliowl", 5)
        self.assertEqual(stage4.run(p, self.files, 5)[0], "timeout")
        worker.side_effect = subprocess.CalledProcessError(1, "daliowl")
        with self.assertRaises(subprocess.CalledProcessError):
            stage4.run(p, self.files, 5)

    def test_data_inclusion(self):
        p = self.write("misc/data.owl", '<owl:DatatypeProperty rdf:about="urn:p">'
                       '<rdfs:subPropertyOf rdf:resource="' + OWL + 'topDataProperty"/>'
                       '</owl:DatatypeProperty>')
        self.assertEqual(stage4.run(p, self.files, 5)[0], "consistent")

    def test_unhandled(self):
        for body, reason in [
            ('<owl:ObjectProperty rdf:about="' + OWL + 'topDataProperty"/>', "built-in"),
            ('<owl:Ontology><owl:imports rdf:resource="urn:absent"/></owl:Ontology>', "unresolved"),
        ]:
            p = self.write("misc/input.owl", body)
            status, line = stage4.run(p, self.files, 5)
            self.assertEqual(status, "unsupported")
            self.assertIn(reason, line)
        p.write_text("@prefix x: <urn:example#> . x:A a <http://www.w3.org/2002/07/owl#Class> .")
        self.assertEqual(len(stage4.load(p, self.files)), 1)  # Turtle, also in a .owl file
        p.write_text("Prefix(:=<urn:example#>) Ontology(SubClassOf(:A :B))")
        self.assertIn("SubClassOf", stage4.load(p, self.files))  # functional syntax
        q = self.write("misc/input.xsd", "<schema/>")
        with self.assertRaisesRegex(Unsupported, "input format"):
            stage4.load(q, self.files)


if __name__ == "__main__":
    unittest.main()

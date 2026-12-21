"""Check the boundary between raw hierarchy comparisons and scored results."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import dl98


def report(name="fss-gcis", correct=2, answer="false"):
    return (f"{name}: entries correct {correct}/3; undecided 0;\n"
            f"RESULT\t{name}\ttrue\t{answer}\t12\tproof+model\n")


def proof(name="fss-gcis", score="3/3"):
    return f"ERRATUM\t{name}\tchecked equivalence\t{score} after alias expansion\n"


class Comparison(unittest.TestCase):
    def test_complete_comparison(self):
        self.assertEqual(dl98.classify("bio", report("bio", 3, "true")), "exact")
        with self.assertRaises(ValueError):
            dl98.classify("bio", report("bio", 2, "true"))

    def test_erratum_requires_full_diagnostic(self):
        for name in ("ckb-gcis", "fss-gcis"):
            self.assertEqual(dl98.classify(name, report(name) + proof(name)), "erratum")
            for suffix in ("", proof("other"), proof(name, "2/3"), proof(name, "4/4")):
                self.assertEqual(dl98.classify(name, report(name) + suffix), "wrong")
        self.assertEqual(dl98.classify("bio", report("bio") + proof("bio")), "wrong")

    @patch("dl98.subprocess.run", side_effect=subprocess.CalledProcessError(1, "dalibench"))
    def test_worker_failure_is_not_a_timeout(self, worker):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "tbox"
            directory.mkdir()
            for i in range(31):
                (directory / f"test{i}.tree").touch()
            with self.assertRaises(subprocess.CalledProcessError):
                dl98.main(directory, 1, 1)


if __name__ == "__main__":
    unittest.main()

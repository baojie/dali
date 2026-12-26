"""Every answer the tutorial announces is the answer the reasoner gives."""
from pathlib import Path
import unittest

import dali
import tour
from tour_lessons import LESSONS

ROOT = Path(__file__).resolve().parent.parent


class TourTest(unittest.TestCase):
    def test_answers(self):
        for lesson in LESSONS:
            onto = dali.Ontology(ROOT / "examples/tour" / lesson["file"])
            for question in lesson["questions"]:
                kind, args, expected = question[:3]
                with self.subTest(file=lesson["file"], kind=kind, args=args):
                    self.assertEqual(tour.evaluate(onto, kind, args, "en")[0], expected)


if __name__ == "__main__":
    unittest.main()

import unittest

import stage3


class ErrataTest(unittest.TestCase):
    def test_without_role(self):
        task = {"premises": [["sub", ["atom", "A"], ["atom", "B"]]], "conclusions": [["sub", ["top"], ["bot"]]]}
        self.assertEqual(stage3.without(task, "r"), {
            "premises": [["sub", ["atom", "A"], ["atom", "B"]], ["sub", ["ex", "r", ["top"]], ["bot"]]],
            "conclusions": None})
        self.assertEqual(len(task["premises"]), 1)


if __name__ == "__main__":
    unittest.main()

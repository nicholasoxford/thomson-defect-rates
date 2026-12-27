"""Small regression tests of the verifier. These tests do not check a theorem."""
import unittest

from scripts.integrity import uncomment
from scripts.replay import reports


class AuditTests(unittest.TestCase):
    def test_nested_lean_comments(self):
        s = "/- example /- sorry -/ -/\n-- a note\nexample : True := by trivial"
        self.assertEqual(uncomment(s).strip(), "example : True := by trivial")
        self.assertIn("admit", uncomment("/- comment -/ by admit"))

    def test_reports(self):
        query = "#print axioms Audit.x\n"
        good = "'Audit.x' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        self.assertEqual(reports(query, good), ["Audit.x"])
        self.assertEqual(reports(query, "'Audit.x' does not depend on any axioms\n"), ["Audit.x"])
        for output in ["", good + good, good.replace("Audit.x", "Audit.y"),
                       good.replace("propext", "sorryAx"), good.replace("propext", "HiddenClaim")]:
            with self.subTest(output=output), self.assertRaises(SystemExit):
                reports(query, output)


if __name__ == "__main__":
    unittest.main()

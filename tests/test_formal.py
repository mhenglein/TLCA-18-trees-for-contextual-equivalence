import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_formal import audit


class AxiomTests(unittest.TestCase):
    def test_exact(self):
        audit("'a' does not depend on any axioms\n'b' depends on axioms: [propext, Quot.sound]",
              {"a": [], "b": ["Quot.sound", "propext"]})

    def test_missing_changed_or_duplicate(self):
        line = "'a' depends on axioms: [propext]"
        for report in ("", line + "\n" + line, line.replace("propext", "Quot.sound"),
                       line.replace("propext", "propext, sorryAx")):
            with self.assertRaises(ValueError):
                audit(report, {"a": ["propext"]})

    def test_policy(self):
        with self.assertRaises(ValueError):
            audit("'a' depends on axioms: [sorryAx]", {"a": ["sorryAx"]})

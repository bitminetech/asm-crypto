#!/usr/bin/env python3
"""Keep the obsolete KZG domain proof out of qualification."""

import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]


class KzgDomainRetirementTests(unittest.TestCase):
    def test_old_domain_proof_cannot_issue_a_receipt(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
        self.assertNotIn("kzg_domain_equal", scope)
        for path in (".github/workflows/ci.yml", ".github/workflows/arm64-equal-pin.yml",
                     "tests/runner/hmac_equal.py", "tests/runner/tick_tables.py"):
            self.assertNotIn("--kzg-domain", (ROOT / path).read_text())


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Keep the migrated inversion caller outside the active equality scope."""

import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]


class X25519InvertRegistrationTests(unittest.TestCase):
    def test_inversion_claim_pending(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
        self.assertNotIn("x25519_invert_equal", scope)
        documentation = (ROOT / "docs/reference/x25519.md").read_text()
        results = documentation.split("### `crypto_x25519_invert`", 1)[1].split("\n### ", 1)[0]
        for row in results.splitlines():
            if row.startswith(("| x86-64", "| ARM64", "| RISC-V")):
                self.assertEqual(row.split("|")[-2].strip(), "")


if __name__ == "__main__":
    unittest.main()

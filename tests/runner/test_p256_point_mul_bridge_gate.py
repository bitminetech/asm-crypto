#!/usr/bin/env python3
"""The point-mul receipt requires both bridge audits and kernel replay."""
from dataclasses import replace
from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal


class BridgeGate(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.output = Path(self.temp.name)
        proof = hmac_equal.P256_POINT_MUL
        (self.output / "p256-point-mul-axioms.log").write_text(
            "".join(f"AXIOMS PASS {name}: []\n" for name in proof.theorems))
        self.axioms = self.output / "p256-point-mul-ethlib-axioms.log"
        self.kernel = self.output / "p256-point-mul-ethlib-kernel.log"
        self.names = sorted(hmac_equal.P256_POINT_MUL_BRIDGE)

    def evidence(self):
        proof = replace(hmac_equal.P256_POINT_MUL, check_artifacts=lambda *args: {})
        with patch.object(hmac_equal, "source_hashes", return_value={}), \
             patch.object(hmac_equal, "commit", return_value="f" * 40):
            return hmac_equal.evidence(self.output, self.output, self.output, proof)

    def test_bridge_audit_and_replay_are_required(self):
        with self.assertRaises(FileNotFoundError):
            self.evidence()
        self.axioms.write_text("".join(f"AXIOMS PASS {n}: []\n" for n in self.names))
        self.kernel.write_text(f"KERNEL PASS {self.names[0]}\n")
        with self.assertRaisesRegex(ValueError, "bridge kernel replay differs"):
            self.evidence()
        self.kernel.write_text("".join(f"KERNEL PASS {n}\n" for n in self.names))
        self.axioms.write_text(f"AXIOMS PASS {self.names[0]}: []\n")
        with self.assertRaisesRegex(ValueError, "bridge axiom audit differs"):
            self.evidence()
        self.axioms.write_text("".join(f"AXIOMS PASS {n}: []\n" for n in self.names))
        result = self.evidence()
        self.assertEqual(result["ethlib_bridge_axiom_audit"], self.names)
        self.assertEqual(result["ethlib_bridge_kernel_replay"], "fresh kernel; successful exit")


if __name__ == "__main__":
    unittest.main()

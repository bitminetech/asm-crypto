#!/usr/bin/env python3
"""The point-mul receipt requires both bridge audits and kernel replay."""
from pathlib import Path
import tempfile
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hmac_equal


class BridgeGate(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.output = Path(self.temp.name)
        self.axioms = self.output / "p256-point-mul-ethlib-axioms.log"
        self.kernel = self.output / "p256-point-mul-ethlib-kernel.log"
        self.names = sorted(hmac_equal.P256_POINT_MUL_BRIDGE)

    def evidence(self):
        return hmac_equal.point_mul_bridge_evidence(self.output)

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

import unittest
from pathlib import Path

from hmac_equal import BLS_G1_DOUBLE, expected_statement


ROOT = Path(__file__).resolve().parents[2]


class BlsG1DoubleRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_consumer_require_the_pinned_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        start = workflow.split("  bls-g1-double-proofs:\n", 1)[1]
        job = start.split("\n  bls-g2-neg-proofs:\n", 1)[0]
        refs = [line for line in workflow.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(refs), 1)
        self.assertEqual(refs[0].count("bls-g1-double-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-g1-double", job)
        self.assertIn("BLS_G1_DOUBLE_EXPECTED_MANIFEST_SHA256", job)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g1-double", trusted)
        self.assertIn("name: bls-g1-double-equal-checked", trusted)

    def test_only_doubling_is_in_scope(self):
        statement = expected_statement(BLS_G1_DOUBLE)
        self.assertEqual(statement.count("bls_g1_double_standard.equal"), 4)
        self.assertEqual(len(BLS_G1_DOUBLE.claims), 13)
        self.assertEqual(len(BLS_G1_DOUBLE.theorems), 4)
        self.assertIn("G1.double", statement)
        self.assertIn("Standard.X86_64.ADX", statement)
        self.assertEqual(len(BLS_G1_DOUBLE.targets), 7)
        self.assertNotIn(".bls_g1_neg.equal", statement)


if __name__ == "__main__":
    unittest.main()

import unittest
from pathlib import Path

from hmac_equal import BLS_FP_INVERSE, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsFpInverseRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-fp-inverse-proofs:\n", 1)[1].split("\n  bls-fp-canonical-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-fp-inverse-proofs"), 1)
        self.assertIn("proofs: --bls-fp-inverse", job)
        self.assertIn("hmac_equal.py check --bls-fp-inverse", job)
        self.assertIn("BLS_FP_INVERSE_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_FP_INVERSE_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP_CANONICAL_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-fp-inverse-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-fp-inverse", trusted)
        self.assertIn("name: bls-fp-inverse-equal-checked", trusted)

    def test_only_fp_inversion_is_in_scope(self):
        statement = expected_statement(BLS_FP_INVERSE)
        self.assertEqual(statement.count(".bls_fp_inverse.equal"), 4)
        self.assertEqual(len(BLS_FP_INVERSE.claims), 13)
        self.assertEqual(len(BLS_FP_INVERSE.theorems), 4)
        self.assertEqual(BLS_FP_INVERSE.functions, ("crypto_bls_fp_inverse",))
        self.assertEqual(RECIPES["bls-fp-inverse"][0], "Proofs.BlsFpInverseStandardEqual")
        self.assertIn("crypto_bls_fp_inverse", BLS_FP_INVERSE.result_functions)


if __name__ == "__main__":
    unittest.main()

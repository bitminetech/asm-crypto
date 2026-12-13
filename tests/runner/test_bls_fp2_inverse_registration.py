import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_FP2_INVERSE, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsFp2InverseRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-fp2-inverse-proofs:\n", 1)[1].split("\n  bls-fp-canonical-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-fp2-inverse-proofs"), 1)
        self.assertIn("tests/runner/check_bls_fp2_inverse_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-fp2-inverse", job)
        self.assertIn("BLS_FP2_INVERSE_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_FP2_INVERSE_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP_CANONICAL_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-fp2-inverse-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-fp2-inverse", trusted)
        self.assertIn("name: bls-fp2-inverse-equal-checked", trusted)

    def test_only_fp2_inversion_is_in_scope(self):
        statement = expected_statement(BLS_FP2_INVERSE)
        self.assertEqual(statement.count("bls_fp2_inverse.equal"), 4)
        self.assertEqual(len(BLS_FP2_INVERSE.claims), 13)
        self.assertEqual(BLS_FP2_INVERSE.functions, ("crypto_bls_fp2_inverse",))
        self.assertEqual(RECIPES["bls-fp2-inverse"][0], "Proofs.BlsFp2InverseEqual")
        self.assertIn("crypto_bls_fp2_inverse", BLS_FP2_INVERSE.result_functions)


if __name__ == "__main__":
    unittest.main()

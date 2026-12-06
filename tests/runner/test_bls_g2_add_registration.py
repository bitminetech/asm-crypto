import unittest
from pathlib import Path

from hmac_equal import BLS_G2_ADD, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsG2AddRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-g2-add-proofs:\n", 1)[1].split("\n  bls-g2-double-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-g2-add-proofs"), 1)
        self.assertIn("proofs: --bls-g2-add", job)
        self.assertIn("hmac_equal.py check --bls-g2-add", job)
        self.assertIn("BLS_G2_ADD_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_G2_ADD_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_G2_DOUBLE_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-g2-add-equal-receipt", receipts)
        self.assertNotIn("--bls-g1-add-affine-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g2-add", trusted)
        self.assertIn("name: bls-g2-add-equal-checked", trusted)

    def test_only_g2_addition_is_in_scope(self):
        statement = expected_statement(BLS_G2_ADD)
        self.assertEqual(statement.count(".bls_g2_add.equal"), 3)
        self.assertEqual(len(BLS_G2_ADD.targets), 7)
        self.assertEqual(BLS_G2_ADD.functions, ("crypto_bls_g2_add",))
        self.assertEqual(RECIPES["bls-g2-add"][0], "Proofs.BlsG2AddEqual")
        self.assertIn("crypto_bls_g2_add", BLS_G2_ADD.result_functions)


if __name__ == "__main__":
    unittest.main()

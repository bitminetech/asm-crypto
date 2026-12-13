import json
import unittest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_PSI2, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsPsi2RegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-psi2-proofs:\n", 1)[1].split("\n  bls-psi-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-psi2-proofs"), 1)
        self.assertIn("check_bls_psi2_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-psi2", job)
        self.assertIn("BLS_PSI2_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_PSI2_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP6_INVERSE_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-psi2-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-psi2", trusted)
        self.assertIn("name: bls-psi2-equal-checked", trusted)

    def test_only_psi2_is_in_scope(self):
        statement = expected_statement(BLS_PSI2)
        self.assertEqual(statement.count(".bls_psi2.equal"), 4)
        self.assertEqual(len(BLS_PSI2.claims), 13)
        self.assertEqual(BLS_PSI2.functions, ("crypto_bls_psi2",))
        self.assertEqual(RECIPES["bls-psi2"][0], "Proofs.BlsPsi2Equal")
        self.assertIn("crypto_bls_psi2", BLS_PSI2.result_functions)

    def test_scope_index_binds_all_thirteen_profiles(self):
        index = json.loads((ROOT / "lean/verification-scope.json").read_text())
        targets = index["bls_psi2_equal"]["targets"]
        self.assertEqual(BLS_PSI2.claims, {
            target: {"profile": scope["abi"], "theorems": scope["theorems"]}
            for target, scope in targets.items()
        })
        for target in targets.values():
            self.assertEqual(target["entries"], ["crypto_bls_psi2"])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()

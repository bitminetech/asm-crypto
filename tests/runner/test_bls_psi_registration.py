import json
import unittest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_PSI, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsPsiRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-psi-proofs:\n", 1)[1].split("\n  bls-fp6-inverse-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-psi-proofs"), 1)
        self.assertIn("check_bls_psi_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-psi", job)
        self.assertIn("BLS_PSI_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_PSI_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP6_INVERSE_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-psi-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-psi", trusted)
        self.assertIn("name: bls-psi-equal-checked", trusted)

    def test_only_psi_is_in_scope(self):
        statement = expected_statement(BLS_PSI)
        self.assertEqual(statement.count(".bls_psi.equal"), 4)
        self.assertEqual(len(BLS_PSI.claims), 13)
        self.assertEqual(BLS_PSI.functions, ("crypto_bls_psi",))
        self.assertEqual(RECIPES["bls-psi"][:2],
                         ("Proofs.BlsPsiEqual", "tests/runner/lean/ExpectedBlsPsiStandard.lean"))
        self.assertIn("crypto_bls_psi", BLS_PSI.result_functions)

    def test_scope_index_binds_all_thirteen_profiles(self):
        index = json.loads((ROOT / "lean/verification-scope.json").read_text())
        targets = index["bls_psi_equal"]["targets"]
        self.assertEqual(BLS_PSI.claims, {
            target: {"profile": scope["abi"], "theorems": scope["theorems"]}
            for target, scope in targets.items()
        })
        for target in targets.values():
            self.assertEqual(target["entries"], ["crypto_bls_psi"])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()

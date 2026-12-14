import json
import unittest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_FP6_INVERSE, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsFp6InverseRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-fp6-inverse-proofs:\n", 1)[1].split("\n  bls-fp-canonical-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-fp6-inverse-proofs"), 1)
        self.assertIn("tests/runner/check_bls_fp6_inverse_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-fp6-inverse", job)
        self.assertIn("BLS_FP6_INVERSE_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_FP6_INVERSE_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP_CANONICAL_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-fp6-inverse-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-fp6-inverse", trusted)
        self.assertIn("name: bls-fp6-inverse-equal-checked", trusted)

    def test_only_fp6_inversion_is_in_scope(self):
        statement = expected_statement(BLS_FP6_INVERSE)
        self.assertEqual(statement.count(".bls_fp6_inverse.equal"), 4)
        self.assertIn("Fp6.inverse", statement)
        self.assertEqual(len(BLS_FP6_INVERSE.claims), 13)
        self.assertEqual(len(BLS_FP6_INVERSE.targets), 7)
        self.assertEqual(BLS_FP6_INVERSE.functions, ("crypto_bls_fp6_inverse",))
        self.assertEqual(RECIPES["bls-fp6-inverse"][0], "Proofs.BlsFp6InverseEqual")
        self.assertIn("crypto_bls_fp6_inverse", BLS_FP6_INVERSE.result_functions)

    def test_scope_index_binds_all_seven_targets(self):
        index = json.loads((ROOT / "lean/verification-scope.json").read_text())
        targets = index["bls_fp6_inverse_equal"]["targets"]
        self.assertEqual(BLS_FP6_INVERSE.claims, {
            target: {"profile": scope["abi"], "theorems": scope["theorems"]}
            for target, scope in targets.items()
        })
        for target in targets.values():
            self.assertEqual(target["entries"], ["crypto_bls_fp6_inverse"])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()

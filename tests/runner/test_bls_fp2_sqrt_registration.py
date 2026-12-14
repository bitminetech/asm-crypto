import json
import unittest
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import BLS_FP2_SQRT, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class BlsFp2SqrtRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  bls-fp2-sqrt-proofs:\n", 1)[1].split("\n  bls-fp-canonical-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("bls-fp2-sqrt-proofs"), 1)
        self.assertIn("check_bls_fp2_sqrt_supporting_proofs.sh", job)
        self.assertIn("*download-vectors", job)
        self.assertIn("hmac_equal.py check --bls-fp2-sqrt", job)
        self.assertIn("BLS_FP2_SQRT_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$BLS_FP2_SQRT_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$BLS_FP_CANONICAL_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--bls-fp2-sqrt-equal-receipt", receipts)
        self.assertNotIn("--bls-fp-pow-equal-receipt", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-fp2-sqrt", trusted)
        self.assertIn("name: bls-fp2-sqrt-equal-checked", trusted)

    def test_only_fp2_square_root_is_in_scope(self):
        statement = expected_statement(BLS_FP2_SQRT)
        self.assertEqual(statement.count("bls_fp2_sqrt.equal"), 4)
        self.assertIn("Fp2.sqrt (toFp2 a.values)", statement)
        self.assertEqual(len(BLS_FP2_SQRT.claims), 13)
        self.assertEqual(len(BLS_FP2_SQRT.targets), 7)
        self.assertEqual(BLS_FP2_SQRT.functions, ("crypto_bls_fp2_sqrt",))
        self.assertEqual(RECIPES["bls-fp2-sqrt"][0], "Proofs.BlsFp2SqrtEqual")
        self.assertIn("crypto_bls_fp2_sqrt", BLS_FP2_SQRT.result_functions)

    def test_scope_index_binds_all_seven_targets(self):
        index = json.loads((ROOT / "lean/verification-scope.json").read_text())
        targets = index["bls_fp2_sqrt_equal"]["targets"]
        self.assertEqual(BLS_FP2_SQRT.claims, {
            target: {"profile": scope["abi"], "theorems": scope["theorems"]}
            for target, scope in targets.items()
        })
        for target in targets.values():
            self.assertEqual(target["entries"], ["crypto_bls_fp2_sqrt"])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()

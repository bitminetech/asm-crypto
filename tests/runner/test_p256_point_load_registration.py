import json
import unittest
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from hmac_equal import P256_POINT_LOAD, expected_statement
from proof_replay_evidence import RECIPES


ROOT = Path(__file__).resolve().parents[2]


class P256PointLoadRegistrationTests(unittest.TestCase):
    def test_producer_and_trusted_verifier_select_the_same_proof(self):
        producer = (ROOT / ".github/workflows/ci.yml").read_text()
        job = producer.split("  p256-point-load-proofs:\n", 1)[1].split("\n  p256-point-add-proofs:\n", 1)[0]
        dependencies = [line for line in producer.splitlines() if "needs: [supporting-proofs," in line]
        self.assertEqual(len(dependencies), 1)
        self.assertEqual(dependencies[0].count("p256-point-load-proofs"), 1)
        self.assertIn("check_p256_point_load_supporting_proofs.sh", job)
        self.assertIn("*download-vectors", job)
        self.assertIn("hmac_equal.py check --p256-point-load", job)
        self.assertIn("P256_POINT_LOAD_EXPECTED_MANIFEST_SHA256", job)
        receipts = producer.split('if [ "$P256_POINT_LOAD_PROOFS_RESULT"', 1)[1].split(
            '          if [ "$P256_POINT_ADD_PROOFS_RESULT"', 1
        )[0]
        self.assertIn("--modular-equal-receipt p256-point-load ", receipts)
        self.assertNotIn("--modular-equal-receipt p256-mod-pow ", receipts)
        trusted = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --p256-point-load", trusted)
        self.assertIn("name: p256-point-load-equal-checked", trusted)

    def test_only_p256_point_load_is_in_scope(self):
        statement = expected_statement(P256_POINT_LOAD)
        self.assertEqual(statement.count("p256_point_load.equal"), 3)
        self.assertIn("Point.decodeUncompressed ⟨v.toArray⟩", statement)
        self.assertEqual(len(P256_POINT_LOAD.claims), 13)
        self.assertEqual(len(P256_POINT_LOAD.targets), 7)
        self.assertEqual(P256_POINT_LOAD.functions, ("crypto_p256_point_load",))
        self.assertEqual(RECIPES["p256-point-load"][0], "Proofs.P256PointLoadEqual")
        self.assertIn("crypto_p256_point_load", P256_POINT_LOAD.result_functions)

    def test_scope_index_binds_all_seven_targets(self):
        index = json.loads((ROOT / "lean/verification-scope.json").read_text())
        targets = index["p256_point_load_equal"]["targets"]
        self.assertEqual(P256_POINT_LOAD.claims, {
            target: {"profile": scope["abi"], "theorems": scope["theorems"]}
            for target, scope in targets.items()
        })
        for target in targets.values():
            self.assertEqual(target["entries"], ["crypto_p256_point_load"])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))


if __name__ == "__main__":
    unittest.main()

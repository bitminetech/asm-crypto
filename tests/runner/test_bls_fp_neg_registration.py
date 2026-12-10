#!/usr/bin/env python3
"""Check that the BLS Fp negation receipt authorizes only its native leaf."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_FP_NEG, check_bls_fp_neg_artifacts, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_neg"
SIBLING = "crypto_bls_fp_add"
CALLER = "crypto_bls_sk_to_pk"


class BlsFpNegRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-fp-neg-proofs:\n", 1)[1].split("\n  x25519-add-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_fp_neg_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-fp-neg", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-fp-neg", pins)
        self.assertIn("name: bls-fp-neg-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_fp_neg_equal"]
        self.assertEqual(BLS_FP_NEG.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_FP_NEG.claims), 7)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(BLS_FP_NEG))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in BLS_FP_NEG.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in BLS_FP_NEG.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, bls_fp_neg_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_receipt_requires_each_accelerated_profile(self):
        targets = set(BLS_FP_NEG.targets)
        baseline = {target: {} for target in targets}
        accelerated = {target: {} for target in targets - {"linux-riscv64"}}
        with patch("check_bls_fp_neg_linked_images.check", side_effect=[baseline, accelerated]):
            result = check_bls_fp_neg_artifacts(ROOT / "build", "llvm-nm", ROOT)
        self.assertEqual(set(result["accelerated"]), set(accelerated))
        for missing in accelerated:
            incomplete = {key: value for key, value in accelerated.items() if key != missing}
            with patch("check_bls_fp_neg_linked_images.check", side_effect=[baseline, incomplete]):
                with self.assertRaisesRegex(ValueError, "six accelerated"):
                    check_bls_fp_neg_artifacts(ROOT / "build", "llvm-nm", ROOT)
        with patch("check_bls_fp_neg_linked_images.check", side_effect=[baseline, OSError("bad image")]):
            with self.assertRaisesRegex(OSError, "bad image"):
                check_bls_fp_neg_artifacts(ROOT / "build", "llvm-nm", ROOT)

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / BLS_FP_NEG.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / BLS_FP_NEG.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, BLS_FP_NEG)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, BLS_FP_NEG)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, BLS_FP_NEG), original)


if __name__ == "__main__":
    unittest.main()

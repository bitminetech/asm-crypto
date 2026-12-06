#!/usr/bin/env python3
"""Check that the BLS G2 negation receipt authorizes only its registered caller."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_neg_linked_images as binder
from hmac_equal import BLS_G2_NEG, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
G2_NEG = "crypto_bls_g2_neg"
SIBLING = "crypto_bls_g2_add"


class BlsG2NegRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-g2-neg-proofs:\n", 1)[1].split("\n  x25519-add-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_g2_neg_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-g2-neg", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --bls-g2-neg", pins)
        self.assertIn("name: bls-g2-neg-equal-checked", pins)
        self.assertIn("args+=(--bls-g2-neg-equal-receipt proof-downloads/bls-g2-neg-proof-checks/checked-equal-bls-g2-neg.json)", ci)
        self.assertIn("check_bls_g2_neg_linked_images.py",
                      (ROOT / "tests/runner/check_bls_g2_neg_supporting_proofs.sh").read_text())

    def test_linked_binder_requires_both_callee_images(self):
        wrapper = (ROOT / binder.IMAGE).read_text()
        fp2 = (ROOT / binder.fp2.MODEL).read_text()
        fp = (ROOT / binder.fp2.add.IMAGE).read_text()
        for model, child_content, field_content in (
            ("Fp2", fp2 + "\n", fp),
            ("Fp", fp2, fp + "\n"),
        ):
            with self.subTest(model=model), \
                 patch.object(binder, "verify", return_value=({}, {}, {}, {})), \
                 patch.object(binder, "image_source", return_value=wrapper), \
                 patch.object(binder.fp2, "image_source", return_value=child_content), \
                 patch.object(binder.fp2.add, "image_source", return_value=field_content):
                with self.assertRaisesRegex(ValueError, f"{model} callee differs from the proved image"):
                    binder.check(ROOT / "build", "llvm-nm", ROOT)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_g2_neg_equal"]
        self.assertEqual(BLS_G2_NEG.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_G2_NEG.claims), 7)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [G2_NEG])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(BLS_G2_NEG))

    def test_only_registered_local_function_with_all_native_caller_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            caller = "crypto_bls_pairing_check"
            for target in BLS_G2_NEG.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {caller} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in BLS_G2_NEG.claims.items()}
            graphs = {isa: {G2_NEG: {caller}, SIBLING: {caller}} for isa, _ in ISAS}
            roles = {G2_NEG: "L0", SIBLING: "L0", caller: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, bls_g2_neg_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(G2_NEG))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(G2_NEG))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / BLS_G2_NEG.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / BLS_G2_NEG.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, BLS_G2_NEG)
            heading = f"### `{G2_NEG}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, BLS_G2_NEG)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, BLS_G2_NEG), original)


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Check that the KZG challenge receipt authorizes only that wrapper."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_CELL_CHALLENGE, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_cell_challenge"
SIBLING = "crypto_kzg_check_cell_indices"
CALLER = "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge"


class KzgCellChallengeRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-cell-challenge-proofs:\n", 1)[1].split("\n  kzg-fr-from-u64-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_cell_challenge_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-cell-challenge", job)
        self.assertIn("vars.KZG_CELL_CHALLENGE_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_CELL_CHALLENGE_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_CELL_CHALLENGE_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_CELL_CHALLENGE_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-cell-challenge", pins)
        self.assertIn("name: kzg-cell-challenge-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_cell_challenge_equal"]
        self.assertEqual(KZG_CELL_CHALLENGE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_CELL_CHALLENGE.claims), 7)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(KZG_CELL_CHALLENGE))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_CELL_CHALLENGE.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_CELL_CHALLENGE.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_cell_challenge_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_CELL_CHALLENGE.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_CELL_CHALLENGE.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_CELL_CHALLENGE)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_CELL_CHALLENGE)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_CELL_CHALLENGE), original)


if __name__ == "__main__":
    unittest.main()

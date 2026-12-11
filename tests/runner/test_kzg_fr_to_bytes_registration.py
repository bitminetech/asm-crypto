#!/usr/bin/env python3
"""Check that the KZG scalar serialization receipt authorizes only that serializer."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_FR_TO_BYTES, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_fr_to_bytes"
SIBLING = "crypto_kzg_fr_from_digest"
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgFrToBytesRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-fr-to-bytes-proofs:\n", 1)[1].split("\n  kzg-fr-from-bytes-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_fr_to_bytes_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-fr-to-bytes", job)
        self.assertIn("vars.KZG_FR_TO_BYTES_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_FR_TO_BYTES_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_FR_TO_BYTES_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_FR_TO_BYTES_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-fr-to-bytes", pins)
        self.assertIn("name: kzg-fr-to-bytes-equal-checked", pins)

    def test_supporting_script_checks_serializer_artifacts(self):
        script = (ROOT / "tests/runner/check_kzg_fr_to_bytes_supporting_proofs.sh").read_text()
        self.assertIn("tests/runner/check_kzg_fr_to_bytes_linked_images.py", script)
        self.assertNotIn("tests/runner/check_kzg_fr_canonical_linked_images.py", script)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_fr_to_bytes_equal"]
        self.assertEqual(KZG_FR_TO_BYTES.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_FR_TO_BYTES.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(KZG_FR_TO_BYTES))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_FR_TO_BYTES.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_FR_TO_BYTES.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_fr_to_bytes_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_FR_TO_BYTES.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_FR_TO_BYTES.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_FR_TO_BYTES)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_FR_TO_BYTES)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_FR_TO_BYTES), original)


if __name__ == "__main__":
    unittest.main()

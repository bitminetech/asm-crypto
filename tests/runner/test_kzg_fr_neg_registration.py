#!/usr/bin/env python3
"""Check that the KZG Fr negation receipt authorizes only its native leaf."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import KZG_FR_NEG, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_fr_neg"
SIBLING = "crypto_kzg_fr_add"
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgFrNegRegistrationTests(unittest.TestCase):
    def test_external_pin_revalidates_the_proof_receipt(self):
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --kzg-fr-neg", pins)
        self.assertIn("name: kzg-fr-neg-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_fr_neg_equal"]
        self.assertEqual(KZG_FR_NEG.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_FR_NEG.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(KZG_FR_NEG))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_FR_NEG.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_FR_NEG.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_fr_neg_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_workflow_runs_its_own_support_and_validates_its_own_receipt(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        section = workflow.split("  kzg-fr-neg-proofs:\n", 1)[1]
        job = section.split("\n  x25519-add-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_fr_neg_supporting_proofs.sh", job)
        self.assertNotIn("tests/runner/check_kzg_cell_indices_supporting_proofs.sh", job)
        self.assertIn("tests/runner/hmac_equal.py check --kzg-fr-neg", job)
        self.assertIn("kzg-fr-neg-proof-checks/checked-equal-kzg-fr-neg.json", workflow)
        runner = (ROOT / "tests/runner/check_kzg_fr_neg_supporting_proofs.sh").read_text()
        self.assertIn("replay_audited_proofs.py Proofs.KzgFrNegEqual", runner)
        self.assertIn("lake env lean tests/runner/lean/KzgFrNegVectors.lean", runner)
        self.assertIn("tests/runner/hmac_equal.py report --kzg-fr-neg", runner)

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_FR_NEG.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_FR_NEG.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_FR_NEG)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_FR_NEG)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_FR_NEG), original)


if __name__ == "__main__":
    unittest.main()

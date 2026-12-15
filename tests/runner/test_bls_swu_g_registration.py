#!/usr/bin/env python3
"""Check that the BLS SWU polynomial receipt authorizes only its native leaf."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_SWU_G, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_swu_g"
SIBLING = "crypto_bls_iso_map_g2"
CALLER = "crypto_bls_simple_swu"


class BlsSwuGRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-swu-g-proofs:\n", 1)[1].split("\n  bls-fp12-cyclotomic-pow-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_swu_g_supporting_proofs.sh", job)
        results_needs = next(line for line in ci.splitlines() if line.startswith("    needs: [supporting-proofs,"))
        self.assertEqual(results_needs.count("bls-swu-g-proofs"), 1)
        self.assertIn("hmac_equal.py check --bls-swu-g", job)
        self.assertIn("vars.BLS_SWU_G_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_SWU_G_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_SWU_G_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_SWU_G_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-swu-g", pins)
        self.assertIn("name: bls-swu-g-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_swu_g_equal"]
        self.assertEqual(BLS_SWU_G.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(BLS_SWU_G.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        statement = expected_statement(BLS_SWU_G)
        self.assertEqual(statement.count(".bls_swu_g.equal"), 4)
        self.assertIn("x * x * x + Aprime * x + Bprime", statement)
        self.assertIn("SailRun env.schedule", statement)
        self.assertEqual(len(BLS_SWU_G.targets), 7)
        self.assertEqual(BLS_SWU_G.functions, (LEAF,))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(BLS_SWU_G))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in BLS_SWU_G.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in BLS_SWU_G.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, bls_swu_g_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / BLS_SWU_G.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / BLS_SWU_G.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, BLS_SWU_G)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, BLS_SWU_G)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, BLS_SWU_G), original)


if __name__ == "__main__":
    unittest.main()

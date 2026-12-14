#!/usr/bin/env python3
"""Check that the BLS quadratic-extension Montgomery scaling receipt authorizes only its native leaf."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import BLS_FP2_MUL_FP, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp2_mul_fp"
SIBLING = "crypto_bls_fp2_square"
CALLER = "crypto_bls_sk_to_pk"


class BlsFp2MulFpRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  bls-fp2-mul-fp-proofs:\n", 1)[1].split("\n  kzg-fr-sub-proofs:", 1)[0]
        self.assertIn("tests/runner/check_bls_fp2_mul_fp_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --bls-fp2-mul-fp", job)
        self.assertIn("vars.BLS_FP2_MUL_FP_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.BLS_FP2_MUL_FP_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.BLS_FP2_MUL_FP_EXPECTED_MANIFEST", job)
        result_dependencies = next(line for line in ci.splitlines() if "needs: [supporting-proofs," in line)
        for dependency in ("bls-fp2-mul-proofs", "bls-fp2-square-proofs", "bls-fp2-mul-fp-proofs"):
            self.assertEqual(result_dependencies.count(dependency + ","), 1)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.BLS_FP2_MUL_FP_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --bls-fp2-mul-fp", pins)
        self.assertIn("name: bls-fp2-mul-fp-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["bls_fp2_mul_fp_equal"]
        self.assertEqual(BLS_FP2_MUL_FP.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        profiles = {f"{system}-{isa}{variant}" for system in ("linux", "windows", "macos")
                    for isa in ("x86_64", "arm64") for variant in ("", "-sha")}
        self.assertEqual(set(BLS_FP2_MUL_FP.claims), profiles | {"linux-riscv64"})
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(BLS_FP2_MUL_FP))

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in BLS_FP2_MUL_FP.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in BLS_FP2_MUL_FP.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, bls_fp2_mul_fp_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / BLS_FP2_MUL_FP.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / BLS_FP2_MUL_FP.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, BLS_FP2_MUL_FP)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, BLS_FP2_MUL_FP)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, BLS_FP2_MUL_FP), original)


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Check that only the independently pinned subtraction entries receive ticks."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import ED25519_FE_SUB, X25519_SUB, expected_statement, source_digest
from tick_tables import ISAS, table


REGISTRATIONS = (
    ("x25519_sub_equal", X25519_SUB, "1300", "crypto_x25519", "crypto_x25519_add", "x25519_sub_claims"),
    ("ed25519_fe_sub_equal", ED25519_FE_SUB, "0100", "crypto_ed25519_public_key", "crypto_ed25519_fe_add",
     "ed25519_fe_sub_claims"),
)
ROOT = Path(__file__).resolve().parents[2]


class Curve25519SubRegistrationTests(unittest.TestCase):
    def test_each_claim_has_its_own_linked_symbol_and_finish_bytes(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())
        for registration, proof, suffix, _, _, _ in REGISTRATIONS:
            with self.subTest(proof=proof.name):
                targets = scope[registration]["targets"]
                self.assertEqual(proof.claims, {
                    target: {"profile": entry["abi"], "theorems": entry["theorems"]}
                    for target, entry in targets.items()
                })
                expected_targets = {
                    "linux-arm64", "linux-riscv64", "linux-x86_64", "macos-arm64",
                    "macos-x86_64", "windows-arm64", "windows-x86_64",
                }
                if proof is ED25519_FE_SUB:
                    expected_targets |= {target + "-sha" for target in expected_targets if target != "linux-riscv64"}
                self.assertEqual(set(proof.claims), expected_targets)
                self.assertEqual(targets["linux-riscv64"]["compressed_return_fetch_suffix_hex"], suffix)
                for target in targets.values():
                    self.assertEqual(tuple(target["entries"]), proof.functions)
                    self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
                other = ED25519_FE_SUB if proof is X25519_SUB else X25519_SUB
                self.assertTrue(proof.theorems.isdisjoint(other.theorems))
                self.assertNotIn(next(iter(other.theorems)), expected_statement(proof))

    def test_receipt_does_not_authorize_siblings_or_missing_targets(self):
        for _, proof, _, caller, sibling, tick_argument in REGISTRATIONS:
            with self.subTest(proof=proof.name), TemporaryDirectory() as directory:
                symbol, = proof.functions
                results = Path(directory)
                for target in proof.claims:
                    (results / f"results-{target}.txt").write_text(f"FUNCTION {caller} PASS\n")
                claims = {target: set(claim["theorems"]) for target, claim in proof.claims.items()}
                graph = {symbol: {caller}, sibling: {caller}}
                graphs = {isa: graph for isa, _ in ISAS}
                roles = {caller: "L2"}
                proof_ticks = {tick_argument: claims}
                self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", table(symbol, "L0", results, graphs, roles, **proof_ticks))
                self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", table(sibling, "L0", results, graphs, roles, **proof_ticks))
                (results / "results-windows-arm64.txt").unlink()
                self.assertIn("| ARM64 | ✅ |  | ✅ |  |", table(symbol, "L0", results, graphs, roles, **proof_ticks))

    def test_normalizer_requires_all_documented_result_tables(self):
        for _, proof, _, _, _, _ in REGISTRATIONS:
            with self.subTest(proof=proof.name), TemporaryDirectory() as directory:
                root = Path(directory)
                doc = root / proof.documentation
                doc.parent.mkdir(parents=True)
                text = (ROOT / proof.documentation).read_text()
                doc.write_text(text)
                original = source_digest(root, doc, proof)
                heading = f"### `{proof.functions[0]}`"
                doc.write_text(text.replace(heading, "### `missing`"))
                with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                    source_digest(root, doc, proof)
                head, tail = text.split(heading, 1)
                doc.write_text(head + heading + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                             "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
                self.assertEqual(source_digest(root, doc, proof), original)


if __name__ == "__main__":
    unittest.main()

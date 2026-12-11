#!/usr/bin/env python3
"""Check SHA512_UPDATE's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import SHA512_UPDATE, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_sha512_update"


class SHA512UpdateRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["sha512_update_equal"]
        self.assertEqual(SHA512_UPDATE.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0100")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(SHA512_UPDATE)
        self.assertEqual(scope["expected_statement"], "tests/runner/lean/ExpectedSHA512Update.lean")
        self.assertEqual(pinned.count("example : Stateless.Equal"), 3)
        for isa in ("ARM64", "X86_64", "RISCV64"):
            self.assertIn(f"{isa}.specification.requirements := {isa}.sha512_update.equal", pinned)

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in SHA512_UPDATE.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_sha512_init"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, sha512_update_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / SHA512_UPDATE.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / SHA512_UPDATE.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, SHA512_UPDATE)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, SHA512_UPDATE), original)
            doc.write_text(text.replace("16000*n + 15000", "16000*n + 14999", 1))
            self.assertNotEqual(source_digest(root, doc, SHA512_UPDATE), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized sha512-update Results content"):
                source_digest(root, doc, SHA512_UPDATE)


if __name__ == "__main__":
    unittest.main()

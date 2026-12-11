#!/usr/bin/env python3
"""Check SHA512_FINAL's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sha512_final_linked_images import IMAGE
from hmac_equal import SHA512_FINAL, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_sha512_final"


class SHA512FinalRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["sha512_final_equal"]
        self.assertEqual(SHA512_FINAL.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(SHA512_FINAL)
        self.assertTrue(pinned.startswith("import Proofs.SHA512Final.AllEqual\n"))
        self.assertEqual(pinned.count("example : Crypto.Baseline.Stateless.Equal"), 3)
        for theorem in SHA512_FINAL.theorems:
            self.assertIn(theorem.removesuffix(".equal") + ".requirements", pinned)
            self.assertIn("  " + theorem + "\n", pinned)

    def test_linked_compressor_binder(self):
        self.assertEqual(IMAGE, "lean/Models/SHA512CallerRebindImage.lean")
        self.assertTrue((ROOT / IMAGE).is_file())

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in SHA512_FINAL.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_sha512_init"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, sha512_final_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / SHA512_FINAL.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / SHA512_FINAL.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, SHA512_FINAL)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, SHA512_FINAL), original)
            doc.write_text(text.replace("64 bytes on x86-64", "63 bytes on x86-64", 1))
            self.assertNotEqual(source_digest(root, doc, SHA512_FINAL), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized sha512-final Results content"):
                source_digest(root, doc, SHA512_FINAL)


if __name__ == "__main__":
    unittest.main()

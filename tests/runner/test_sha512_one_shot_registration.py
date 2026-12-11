#!/usr/bin/env python3
"""Check SHA512_ONE_SHOT's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sha512_linked_images import OFFSETS, POOLS, SUFFIXES
from check_sha512_one_shot_linked_images import check as check_linked_images
from hmac_equal import SHA512_ONE_SHOT, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_sha512"


class SHA512OneShotRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["sha512_one_shot_equal"]
        self.assertEqual(SHA512_ONE_SHOT.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 13)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "1300")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(SHA512_ONE_SHOT)
        self.assertTrue(pinned.startswith("import Proofs.SHA512OneShot.AllEqual\n"))
        self.assertEqual(pinned.count("example : Crypto.Baseline.Stateless.Equal"), 3)
        for theorem in SHA512_ONE_SHOT.theorems:
            self.assertIn(theorem.removesuffix(".equal") + ".requirements", pinned)
            self.assertIn("  " + theorem + "\n", pinned)

    def test_report_preserves_linked_call_sites_across_json(self):
        profiles = {
            target: {"routines": {ENTRY: {
                "calls": {44: "crypto_sha512_init"},
                "callee_images": {"crypto_sha512_update": {"calls": {136: "crypto_sha512_blocks"}}},
            }}}
            for target in SHA512_ONE_SHOT.claims
        }
        with patch("check_sha512_one_shot_linked_images.exact_images", return_value=profiles.items()):
            report = check_linked_images(ROOT / "build")
        self.assertEqual(report, json.loads(json.dumps(report)))
        wrapper = report["linux-arm64"]["routines"][ENTRY]
        self.assertEqual(wrapper["calls"], {"44": "crypto_sha512_init"})
        self.assertEqual(wrapper["callee_images"]["crypto_sha512_update"]["calls"], {"136": "crypto_sha512_blocks"})

    def test_exact_helper_and_literal_offsets(self):
        self.assertEqual(SUFFIXES, ("", "_init", "_update", "_final", "_blocks"))
        self.assertEqual(OFFSETS["x86_64"], (0, 80, 176, 496, 784))
        self.assertEqual(OFFSETS["arm64"], (0, 112, 160, 464, 704))
        self.assertEqual(OFFSETS["riscv64"], (0, 96, 176, 464, 784))
        for arch, offsets in OFFSETS.items():
            self.assertLess(offsets[-1], POOLS[arch][0])
            self.assertEqual(POOLS[arch][1] - POOLS[arch][0], 640)

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in SHA512_ONE_SHOT.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_sha512_init"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, sha512_one_shot_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / SHA512_ONE_SHOT.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / SHA512_ONE_SHOT.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, SHA512_ONE_SHOT)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, SHA512_ONE_SHOT), original)
            doc.write_text(text.replace("1032 bytes below", "1024 bytes below", 1))
            self.assertNotEqual(source_digest(root, doc, SHA512_ONE_SHOT), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized sha512-one-shot Results content"):
                source_digest(root, doc, SHA512_ONE_SHOT)


if __name__ == "__main__":
    unittest.main()

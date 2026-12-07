#!/usr/bin/env python3
"""Check ED25519_PUBLIC_KEY's target, typed theorem, and Results registration."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_ed25519_public_key_linked_images import LITERAL_CONSTRUCTORS, PROFILE_NAMES, linked_extents
from hmac_equal import ED25519_PUBLIC_KEY, expected_statement, source_digest
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_ed25519_public_key"


class Ed25519PublicKeyRegistrationTests(unittest.TestCase):
    def test_claims_bind_every_target_to_the_top_level_statement(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["ed25519_public_key_equal"]
        self.assertEqual(ED25519_PUBLIC_KEY.claims, {
            target: {"profile": metadata["abi"], "theorems": metadata["theorems"]}
            for target, metadata in scope["targets"].items()
        })
        self.assertEqual(len(scope["targets"]), 7)
        self.assertEqual(scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"], "0100")
        for metadata in scope["targets"].values():
            self.assertEqual(metadata["entries"], [ENTRY])
            self.assertTrue((ROOT / metadata["statement_modules"][ENTRY]).is_file())
        pinned = expected_statement(ED25519_PUBLIC_KEY)
        self.assertTrue(pinned.startswith("import Proofs.Ed25519PublicKey.AllEqual\n"))
        self.assertEqual(pinned.count("example : Crypto.Baseline.Stateless.Equal"), 3)
        for theorem in ED25519_PUBLIC_KEY.theorems:
            self.assertIn(theorem.removesuffix(".equal") + ".requirements", pinned)
            self.assertIn("  " + theorem + "\n", pinned)

    def test_linked_scope_covers_every_routine_and_literal(self):
        source = (ROOT / "lean/Proofs/Ed25519PublicKey/LinkedScope.lean").read_text()
        routines = linked_extents(source, "routineExtent")
        constants = linked_extents(source, "literalExtent")
        self.assertEqual(len(routines), 5 * 16)
        profiles = set(PROFILE_NAMES.values())
        self.assertEqual(set(constants), {
            (profile, literal) for profile in profiles for literal in LITERAL_CONSTRUCTORS.values()
        })
        self.assertEqual({
            profile: constants[profile, "blockCount"] for profile in profiles
        }, {
            "armUnix": (-8, 8), "armWindows": (27512, 8),
            "x86Unix": (0, 0), "x86Windows": (0, 0), "rvLinux": (0, 0),
        })
        self.assertEqual(routines["rvLinux", "publicKey"], (0, 96))
        self.assertEqual(routines["rvLinux", "shaBlocks"], (-2256, 1540))

    def test_receipt_needs_runtime_results_and_does_not_tick_siblings(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            claims = {target: {ENTRY} for target in ED25519_PUBLIC_KEY.claims}
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {ENTRY} PASS\n")
            sibling = "crypto_ed25519_fe_add"
            graphs = {isa: {sibling: {ENTRY}} for isa, _ in ISAS}
            roles = {ENTRY: "L2"}

            def row(symbol, role, receipt):
                return table(symbol, role, results, graphs, roles, ed25519_public_key_claims=receipt)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| RISC-V | ✅ |  |  | ✅ |", row(ENTRY, "L2", claims))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(ENTRY, "L2", None))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling, "L0", claims))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(ENTRY, "L2", claims))

    def test_results_digest_preserves_scope_and_pins_timing_contract(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / ED25519_PUBLIC_KEY.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / ED25519_PUBLIC_KEY.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, ED25519_PUBLIC_KEY)
            head, tail = text.split(f"### `{ENTRY}`", 1)
            doc.write_text(head + f"### `{ENTRY}`" + tail.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, ED25519_PUBLIC_KEY), original)
            doc.write_text(text.replace("16-byte stack alignment", "8-byte stack alignment", 1))
            self.assertNotEqual(source_digest(root, doc, ED25519_PUBLIC_KEY), original)
            doc.write_text(head + "### `missing`" + tail)
            with self.assertRaisesRegex(ValueError, "unrecognized ed25519-public-key Results content"):
                source_digest(root, doc, ED25519_PUBLIC_KEY)


if __name__ == "__main__":
    unittest.main()

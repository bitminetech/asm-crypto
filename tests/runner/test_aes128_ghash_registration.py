#!/usr/bin/env python3
"""Check that the GHASH receipt covers the local GHASH leaf on seven targets."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ghash_linked_images import IMAGE, LAYOUT, model_chunks
from hmac_equal import AES_GHASH
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_aes128_ghash"
CALLER = "crypto_aes128_gcm_ae"
SIBLING = "crypto_aes128_bitslice"


class GhashRegistrationTests(unittest.TestCase):
    def test_claims_match_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["aes128_ghash_equal"]
        self.assertEqual(len(AES_GHASH.claims), 7)
        self.assertEqual(AES_GHASH.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        for entry in scope["targets"].values():
            self.assertEqual(entry["entries"], [LEAF])
            self.assertTrue((ROOT / entry["statement_modules"][LEAF]).is_file())

    def test_model_offsets_are_checked_independently_of_instruction_bytes(self):
        source = (ROOT / IMAGE).read_text()
        for isa, (_, size) in LAYOUT.items():
            self.assertEqual(sum(map(len, model_chunks(source, isa, size))), size)
        altered = source.replace("(0x1, #[0x55])", "(0x2, #[0x55])")
        with self.assertRaisesRegex(ValueError, "invalid Lean GHASH instruction offset"):
            model_chunks(altered, "x86_64", LAYOUT["x86_64"][1])

    def test_receipt_grants_no_tick_to_its_caller_or_other_leaves(self):
        claims = {target: {LEAF} for target in AES_GHASH.claims}
        graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
        roles = {LEAF: "L0", CALLER: "L2", SIBLING: "L0"}
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")

            def rows(function):
                return table(function, roles[function], results, graphs, roles, aes_ghash_claims=claims)

            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", rows(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", rows(CALLER))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", rows(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", rows(LEAF))


if __name__ == "__main__":
    unittest.main()

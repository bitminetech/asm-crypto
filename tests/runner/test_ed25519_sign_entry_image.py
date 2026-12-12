#!/usr/bin/env python3
"""Test rejected signing-entry mutations in linked ELF images."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_ed25519_public_key_linked_images import expected_constants
from check_ed25519_scalar_reduce_linked_images import modulus_record
from check_ed25519_sign_entry_image import LITERALS, ROOT, image, inspect


class SigningEntryMutations(unittest.TestCase):
    def check_entry(self, runner, isa, expected, suffix, **closure):
        return inspect(runner, "linux", isa, "llvm-nm", expected, suffix,
                       modulus_record(ROOT), expected_constants()["base_point"], False, **closure)

    def mutate(self, runner, pattern, offset):
        binary = runner.read_bytes()
        location = binary.index(pattern)
        self.assertEqual(binary.find(pattern, location + 1), -1, "ambiguous mutation")
        pos = location + offset
        corrupted = binary[:pos] + bytes([binary[pos] ^ 1]) + binary[pos + 1:]
        self.output.write_bytes(corrupted)

    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.output = Path(work.name) / "runner"

    def test_call_opcode_or_displacement_changes(self):
        isa = "x86_64"
        runner = ROOT / "build" / f"linux-{isa}" / "runner"
        expected, suffix = image(ROOT, LITERALS[isa][0])
        self.check_entry(runner, isa, expected, suffix)
        self.mutate(runner, b"".join(expected), 104)
        with self.assertRaisesRegex(ValueError, "signing bytes differ"):
            self.check_entry(self.output, isa, expected, suffix)
        changed = expected.copy()
        call = changed[23]
        changed[23] = bytes([call[0], call[1] ^ 1]) + call[2:]
        with self.assertRaisesRegex(ValueError, "signing call targets differ"):
            self.check_entry(self.output, isa, changed, suffix)

    def test_modulus_and_base_point_change(self):
        isa = "arm64"
        runner = ROOT / "build" / f"linux-{isa}" / "runner"
        expected, suffix = image(ROOT, LITERALS[isa][0])
        self.check_entry(runner, isa, expected, suffix)
        for literal, offset in ((modulus_record(ROOT), 72), (expected_constants()["base_point"], 64)):
            with self.subTest(offset=offset):
                self.mutate(runner, literal, offset)
                with self.assertRaisesRegex(ValueError, "signing literal differs"):
                    self.check_entry(self.output, isa, expected, suffix)

    def test_riscv_fetch_suffix_changes(self):
        isa = "riscv64"
        runner = ROOT / "build" / f"linux-{isa}" / "runner"
        expected, suffix = image(ROOT, LITERALS[isa][0])
        self.check_entry(runner, isa, expected, suffix)
        code = b"".join(expected)
        self.mutate(runner, code + suffix, len(code))
        with self.assertRaisesRegex(ValueError, "signing fetch suffix differs"):
            self.check_entry(self.output, isa, expected, suffix)

    def test_transitive_sha512_fetch_and_constants_change(self):
        isa = "riscv64"
        runner = ROOT / "build" / f"linux-{isa}" / "runner"
        expected, suffix = image(ROOT, LITERALS[isa][0])
        linked = json.loads((ROOT / "build/verification/ed25519-sign-riscv64-linked.source.json").read_text())
        options = {"riscv64_linked": linked}
        self.check_entry(runner, isa, expected, suffix, **options)
        for item in linked["unix"]:
            if item["label"] not in {"sha512_update", "sha512_round_constants"}:
                continue
            body = bytes(item["bytes"])
            with self.subTest(section=item["label"]):
                self.mutate(runner, body, len(body) - 1)
                with self.assertRaisesRegex(ValueError, "signing literal differs"):
                    self.check_entry(self.output, isa, expected, suffix, **options)


if __name__ == "__main__":
    unittest.main()

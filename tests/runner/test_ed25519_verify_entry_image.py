#!/usr/bin/env python3
"""Reject isolated mutations to the linked verifier entry and its data."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_ed25519_public_key_linked_images import expected_constants
from check_ed25519_scalar_reduce_linked_images import modulus_record
from check_ed25519_verify_entry_image import PROFILES, ROOT, image, inspect


class VerifyEntryMutations(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.output = Path(work.name) / "runner"
        self.order = modulus_record(ROOT)
        self.base_point = expected_constants()["base_point"]

    def entry(self, isa):
        runner = ROOT / "build" / f"linux-{isa}" / "runner"
        expected, suffix = image(ROOT, PROFILES[isa][0])
        self.check_entry(runner, isa, expected, suffix)
        return runner, expected, suffix

    def check_entry(self, runner, isa, expected, suffix):
        return inspect(runner, "linux", isa, "llvm-nm", expected, suffix, self.order, self.base_point)

    def mutate(self, runner, pattern, offset):
        binary = runner.read_bytes()
        location = binary.index(pattern)
        self.assertEqual(binary.find(pattern, location + 1), -1, "ambiguous mutation")
        pos = location + offset
        self.output.write_bytes(binary[:pos] + bytes([binary[pos] ^ 1]) + binary[pos + 1:])

    def test_status_write(self):
        isa = "arm64"
        runner, expected, suffix = self.entry(isa)
        self.mutate(runner, b"".join(expected), 0x17c)
        with self.assertRaisesRegex(ValueError, "verifier bytes differ"):
            self.check_entry(self.output, isa, expected, suffix)

    def test_redirected_decoder_matches_candidate_bytes_but_not_linked_symbol(self):
        isa = "x86_64"
        runner, expected, suffix = self.entry(isa)
        parcel = 13
        self.assertEqual(expected[parcel][0], 0xe8)
        offset = sum(map(len, expected[:parcel])) + 1
        self.mutate(runner, b"".join(expected), offset)
        changed = expected.copy()
        call = changed[parcel]
        changed[parcel] = bytes([call[0], call[1] ^ 1]) + call[2:]
        with self.assertRaisesRegex(ValueError, "verifier calls do not target"):
            self.check_entry(self.output, isa, changed, suffix)

    def test_order_and_base_point_literals(self):
        isa = "arm64"
        runner, expected, suffix = self.entry(isa)
        for literal, offset in ((self.order, 0), (self.base_point, 64)):
            with self.subTest(offset=offset):
                self.mutate(runner, literal, offset)
                with self.assertRaisesRegex(ValueError, "verifier literal differs"):
                    self.check_entry(self.output, isa, expected, suffix)

    def test_riscv_return_fetch_suffix(self):
        isa = "riscv64"
        runner, expected, suffix = self.entry(isa)
        position = 0x1e0
        code = b"".join(expected)
        self.mutate(runner, code, position)
        changed = expected.copy()
        index = next(i for i in range(len(changed)) if sum(map(len, changed[:i])) == position)
        byte = changed[index]
        changed[index] = bytes([byte[0] ^ 1]) + byte[1:]
        with self.assertRaisesRegex(ValueError, "verifier RV64 return fetch suffix differs"):
            self.check_entry(self.output, isa, changed, suffix)


if __name__ == "__main__":
    unittest.main()

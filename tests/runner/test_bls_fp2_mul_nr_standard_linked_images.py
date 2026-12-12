#!/usr/bin/env python3
"""Negative checks for the linked Fp2 multiplication by 1 + u wrapper."""
import struct
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_mul_nr_standard_linked_images as target


def file_offset(data, address):
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    for index in range(header[9]):
        position = header[4] + index * header[8]
        kind, flags, offset, start, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, position)
        if kind == 1 and flags & 7 == 5 and start <= address < start + size:
            return offset + address - start
    raise ValueError("address outside executable file segments")


class Mutations(unittest.TestCase):
    def mutate(self, isa, address, message, runner="runner"):
        original = target.ROOT / "build" / ("linux-" + isa) / runner
        entry, _ = target.region("linux", original, isa, target.LEAF, target.SIZE[isa], "llvm-nm")
        data = bytearray(original.read_bytes())
        offset = file_offset(data, entry + address)
        data[offset] ^= 1 << (4 if isa == "riscv64" and address < target.SIZE[isa] else 0)
        with TemporaryDirectory() as directory:
            copy = Path(directory) / "mutated"
            copy.write_bytes(data)
            with self.assertRaisesRegex(ValueError, message):
                target.inspect(copy, "linux", isa, "llvm-nm", "llvm-objdump")

    def test_misrouted_scalar_calls_are_rejected(self):
        for isa, runner, site in (("arm64", "runner", 36), ("x86_64", "runner", 21),
                                  ("x86_64", "runner-sha", 38), ("riscv64", "runner", 23)):
            with self.subTest(isa=isa, runner=runner):
                self.mutate(isa, site, "wrong scalar target", runner)

    def test_fp6_call_misrouting_is_rejected(self):
        isa = "x86_64"
        original = target.ROOT / "build" / ("linux-" + isa) / "runner"
        site, _, size = target.CALLER_SITES[isa]
        entry, _ = target.region("linux", original, isa, target.CALLER, target.CALLER_SIZE[isa], "llvm-nm")
        data = bytearray(original.read_bytes())
        data[file_offset(data, entry + site + 1)] ^= 1
        with TemporaryDirectory() as directory:
            copy = Path(directory) / "mutated"
            copy.write_bytes(data)
            with self.assertRaisesRegex(ValueError, "does not call the standard Fp2 multiplication"):
                target.inspect_caller(copy, "linux", isa, "llvm-nm")

    def test_wrong_return_fetch_suffix_is_rejected(self):
        self.mutate("riscv64", target.SIZE["riscv64"], "compressed-return fetch suffix")


if __name__ == "__main__":
    unittest.main()

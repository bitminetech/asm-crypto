#!/usr/bin/env python3
"""Reject an altered SHA instruction, a changed round constant and a variant swap."""
import os
from pathlib import Path
import re
import sys
from shutil import copytree
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_sha256_linked_images import ROOT, check_target, expected_model

CANDIDATE = Path(os.environ.get("SHA256_CANDIDATE", ROOT))
BUILD = Path(os.environ.get("SHA256_BUILD", CANDIDATE / "build"))


class ImageMutations(unittest.TestCase):
    def check_mutation(self, name, update, pattern):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            models = root / "lean" / "Models"
            copytree(CANDIDATE / "lean" / "Models", models)
            source = models / (name + ".lean")
            source.write_text(update(source.read_text()))
            directory = BUILD / "linux-arm64"
            with self.assertRaisesRegex(ValueError, pattern):
                check_target(directory, directory / "runner-sha", "linux", "arm64", "-sha", root, "llvm-nm")

    def test_sha_opcode(self):
        self.check_mutation(
            "ARM64SHA256SHAImage",
            lambda code: code.replace("0x5e104020", "0x5e105020", 1),
            "instructions or constants differ")

    def test_round_constant(self):
        self.check_mutation(
            "ARM64SHA256SHAImage",
            lambda code: code.replace("0x428a2f98", "0x428a2f99", 1),
            "instructions or constants differ")

    def test_swapped_binary(self):
        directory = BUILD / "linux-x86_64"
        with self.assertRaisesRegex(ValueError, "wrong SHA-256 code symbol extent"):
            check_target(directory, directory / "runner", "linux", "x86_64", "-sha", CANDIDATE, "llvm-nm")

    def test_altered_linked_instruction(self):
        directory = BUILD / "linux-x86_64"
        model, _, _ = expected_model("x86_64", "-sha", CANDIDATE)
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "runner-sha"
            data = bytearray((directory / binary.name).read_bytes())
            pos = data.index(model)
            self.assertEqual(data.count(model), 1)
            instruction = re.search(b"\x0f\x38\xcb\xd1", model)
            self.assertIsNotNone(instruction)
            data[pos + instruction.start() + 2] ^= 1
            binary.write_bytes(data)
            with self.assertRaisesRegex(ValueError, "instructions or constants differ"):
                check_target(directory, binary, "linux", "x86_64", "-sha", CANDIDATE, "llvm-nm")


if __name__ == "__main__":
    unittest.main()

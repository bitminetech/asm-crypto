#!/usr/bin/env python3
"""Bind the original X25519 A24 multiplication symbol in all 13 linked profiles."""

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_x25519_add_linked_images import ROOT, check as bind_leaf
from check_arm64_artifacts import require

LAYOUT = {
    "arm64": ("ARM64.instructions", 183, 120),
    "x86_64": ("X86_64.instructions", 62, 111),
    "riscv64": ("RISCV64.instructions", 243, 130),
}


def check(build, nm="llvm-nm", root=ROOT):
    source = (root / "lean/Models/X25519MulA24Image.lean").read_text()
    suffix = re.findall(r"^def returnFetchSuffix : BitVec 16 := 0x([0-9a-f]{4})$", source, re.M)
    require(suffix == ["6194"], "RV64 Sail return-fetch parcel differs")
    return bind_leaf(build, nm, root, leaf="crypto_x25519_mul_a24",
                     image="lean/Models/X25519MulA24Image.lean", layout=LAYOUT,
                     variants=True, riscv_suffix=bytes.fromhex("9461"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2))

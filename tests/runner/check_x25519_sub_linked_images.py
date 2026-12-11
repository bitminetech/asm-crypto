#!/usr/bin/env python3
"""Bind the original X25519 subtraction symbol in all 13 linked profiles."""

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_x25519_add_linked_images import ROOT, check as bind_leaf
from check_arm64_artifacts import require

LAYOUT = {
    "arm64": ("ARM64.instructions", 183, 84),
    "x86_64": ("X86_64.instructions", 62, 78),
    "riscv64": ("RISCV64.instructions", 243, 198),
}


def check(build, nm="llvm-nm", root=ROOT):
    rv_model = (root / "lean/Proofs/Ed25519Sub/RISCV64Ambient.lean").read_text()
    parcels = re.findall(r"suffix : call.cpu.mem.read16 \(base \+ 198#64\) = 0x([0-9a-f]{4})", rv_model)
    require(parcels == ["0001"], "RV64 Sail return-fetch parcel differs")
    return bind_leaf(build, nm, root, leaf="crypto_x25519_sub",
                     image="lean/Models/Ed25519SubImage.lean", layout=LAYOUT,
                     variants=True, riscv_suffix=bytes.fromhex("0100"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build), indent=2))

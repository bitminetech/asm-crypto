#!/usr/bin/env python3
"""Bind the X25519 multiplication leaf in all 13 linked profiles."""

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_x25519_add_linked_images import ROOT, check as bind_leaf

LAYOUT = {
    "arm64": ("ARM64.instructions", 183, 592),
    "x86_64": ("X86_64.instructions", 62, 545),
    "riscv64": ("RISCV64.instructions", 243, 660),
}
IMAGE = "lean/Models/X25519MulStandardImage.lean"


def check(build, nm="llvm-nm", root=ROOT):
    source = (root / IMAGE).read_text()
    suffix = re.findall(r"^def returnFetchSuffix : BitVec 16 := 0x([0-9a-f]{4})$", source, re.M)
    require(suffix == ["0013"], "RV64 Sail return-fetch parcel differs")
    return bind_leaf(build, nm, root, leaf="crypto_x25519_mul", image=IMAGE, layout=LAYOUT,
                     variants=True, riscv_suffix=bytes.fromhex("1300"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm), indent=2, sort_keys=True))

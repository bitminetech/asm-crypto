#!/usr/bin/env python3
"""Bind the local Ed25519 scalar multiplier to the shared Montgomery image."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_modular_add_linked_images import check_leaf

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/Ed25519ScalarMulImage.lean"
LEAF = "crypto_ed25519_scalar_mul"


def check(build, nm, root):
    return check_leaf(build, nm, root, kind="ed25519", image=IMAGE, leaf=LEAF)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), sort_keys=True, indent=2))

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
    # Bind both the standalone leaf and the actual reduction caller and record.
    from check_ed25519_scalar_reduce_linked_images import check as check_caller
    caller = check_caller(build, nm, root)
    baseline = check_leaf(build, nm, root, kind="ed25519", image=IMAGE, leaf=LEAF)
    accelerated = check_leaf(build, nm, root, kind="ed25519", image=IMAGE, leaf=LEAF, accelerated=True)
    leaf = {**baseline, **{f"{name}-sha": value for name, value in accelerated.items()}}
    if set(leaf) != set(caller):
        raise ValueError("scalar multiplication leaf and caller profiles differ")
    return {name: {"leaf": record, "caller": caller[name]} for name, record in leaf.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), sort_keys=True, indent=2))

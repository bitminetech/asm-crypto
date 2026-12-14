#!/usr/bin/env python3
"""Bind the local secp256k1 Montgomery multiplication symbol on each target."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_modular_add_linked_images import check_leaf
from check_ed25519_scalar_mul_linked_images import IMAGE, ROOT


def check(build, nm, root):
    leaf = "crypto_secp256k1_mod_mul"
    baseline = check_leaf(build, nm, root, kind="secp256k1", image=IMAGE, leaf=leaf)
    accelerated = check_leaf(build, nm, root, kind="secp256k1", image=IMAGE, leaf=leaf, accelerated=True)
    return {**baseline, **{f"{name}-sha": value for name, value in accelerated.items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), sort_keys=True, indent=2))

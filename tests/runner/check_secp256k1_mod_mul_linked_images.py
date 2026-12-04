#!/usr/bin/env python3
"""Bind the local secp256k1 Montgomery multiplication symbol on each target."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_modular_add_linked_images import check_leaf
from check_p256_mod_mul_linked_images import IMAGE, ROOT


def check(build, nm, root):
    return check_leaf(build, nm, root, kind="secp256k1", image=IMAGE, leaf="crypto_secp256k1_mod_mul")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), sort_keys=True, indent=2))

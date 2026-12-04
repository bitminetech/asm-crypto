#!/usr/bin/env python3
"""Bind the Ed25519 field multiplication leaf to all seven target images."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_x25519_mul_linked_images import ROOT, check_field_multiply


def check(build, nm="llvm-nm", root=ROOT, objdump="llvm-objdump", linker="ld64.lld"):
    return check_field_multiply(build, nm, root, objdump, linker, member="ed25519.o",
                                symbol="crypto_ed25519_fe_mul", archive_symbol="crypto_ed25519_public_key")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, objdump=args.objdump, linker=args.linker), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Bind the local P-256 Montgomery multiplication routine on each target."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp_sub_linked_images import chunks
from check_modular_add_linked_images import TARGETS, check_leaf
from check_x25519_add_linked_images import loaded_code, symbol

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/Ed25519ScalarMulImage.lean"
LEAF = "crypto_p256_mod_mul"


def check(build, nm, root):
    baseline = check_leaf(build, nm, root, kind="p256", image=IMAGE, leaf=LEAF)
    accelerated = check_leaf(build, nm, root, kind="p256", image=IMAGE, leaf=LEAF, accelerated=True)
    return {**baseline, **{f"{name}-sha": value for name, value in accelerated.items()}}


def derive(build):
    modules = []
    for isa, (namespace, machine) in TARGETS.items():
        image = build / f"linux-{isa}" / "runner"
        _, size = symbol(image, "llvm-nm", leaf=LEAF, elf=True)
        address, data = loaded_code(image, machine, size, "llvm-nm", leaf=LEAF)
        instructions = chunks(image, address, data, isa, "llvm-objdump")
        rows = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in inst) + "]" for inst in instructions]
        name = f"Crypto.Ed25519.ScalarMulImage.{namespace}"
        modules.append(f"namespace {name}\n\ndef instructions : List (Array UInt8) := [\n"
                       + ",\n".join(rows) + f"\n]\n\nend {name}\n")
    return "\n".join(modules)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        options.derive_image.write_text(derive(options.build), encoding="utf-8")
    print(json.dumps(check(options.build, "llvm-nm", ROOT), sort_keys=True, indent=2))

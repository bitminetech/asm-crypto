#!/usr/bin/env python3
"""Bind the HKDF entry points and their linked HMAC callees to the Linux runners."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_linked_images import ROUTINES, TARGETS, check as check_hmac, read_images, require

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/HKDFSHA256Image.lean"
HKDF_ROUTINES = {"extract": ("crypto_hkdf_extract", "T"), "expand": ("crypto_hkdf_expand", "T")}


def images(build, nm):
    return {
        target: read_images(build / f"linux-{target}" / "runner", nm, machine, code_size, image_size,
                            {"entry": ROUTINES["entry"], **HKDF_ROUTINES})
        for target, (_, machine, code_size, image_size) in TARGETS.items()
    }


def render_image(runners):
    parts = [
        "import Models.HMACSHA256Image\n",
        "/-! Linked Linux HKDF text. Offsets share the HMAC entry as their base. -/\n",
        "namespace Crypto.HKDFSHA256\n",
    ]
    for target, (namespace, *_) in TARGETS.items():
        routines = runners[target]
        base = routines["entry"][0]
        parts.append(f"namespace {namespace}\n")
        for name in HKDF_ROUTINES:
            address, code = routines[name]
            rows = [", ".join(f"0x{byte:02x}" for byte in code[i:i + 16])
                    for i in range(0, len(code), 16)]
            parts.append(f"def {name} : Crypto.HMACSHA256.Routine := ⟨{address - base}, #[\n  "
                         + ",\n  ".join(rows) + "\n]⟩\n")
        parts.append(f"end {namespace}\n")
    parts.append("end Crypto.HKDFSHA256\n")
    return "\n".join(parts)


def check(build, nm, root):
    hmac = check_hmac(build, nm, root)
    linked = images(build, nm)
    require(render_image(linked) == (root / IMAGE).read_text(),
            "linked HKDF routine bytes or offsets differ from the Lean image")
    for target, routines in linked.items():
        report = hmac[f"linux-{target}"]
        base = routines["entry"][0]
        require(base == report["entry_address"], "HMAC and HKDF use different load addresses")
        for name, (symbol, _) in HKDF_ROUTINES.items():
            address, code = routines[name]
            report["routines"][symbol] = {
                "offset": address - base, "bytes": len(code),
                "sha256": hashlib.sha256(code).hexdigest(),
            }
    return hmac


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--render", action="store_true",
                        help="print the Lean image extracted from the built Linux runners")
    args = parser.parse_args()
    if args.render:
        print(render_image(images(args.build, args.nm)), end="")
    else:
        print(json.dumps(check(args.build, args.nm, ROOT), indent=2))

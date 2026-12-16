#!/usr/bin/env python3
"""Exercise byte-level rejections for the G2 scalar multiplication image and its linked dependencies."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_mul_linked_images as linked

NM = "llvm-nm"


def rejects(action, reason):
    try:
        action()
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise ValueError(f"expected rejection: {reason}")


def change(path, target, context, offset):
    data = bytearray(path.read_bytes())
    start = data.find(context)
    if start < 0 or data.find(context, start + 1) >= 0:
        raise ValueError(f"{path}: mutation context is missing or ambiguous")
    data[start + offset] ^= 1
    target.write_bytes(data)


def check(build, root):
    profiles = linked.check(build, NM, root)
    with TemporaryDirectory(prefix="bls-g2-mul-mutations-") as temp:
        scratch = Path(temp)
        altered = scratch / "changed-image"
        for profile, receipt in sorted(profiles.items()):
            platform = profile.removesuffix("-sha")
            accelerated = profile != platform
            os_name, isa = platform.split("-", 1)
            archive = build / platform / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            probe = scratch / profile
            exported = ("_" if os_name == "macos" else "") + linked.addition.EXPORTED
            linked.common.relink(isa, os_name, archive, probe, exported, "ld.lld", "lld-link", "ld64.lld")
            children = receipt["children"]
            baseline = linked.inspect(probe, os_name, isa, NM, children)
            _, raw = linked.common.region(os_name, probe, isa, "crypto_bls_g2_mul", linked.SIZES[isa], NM)
            displacement = {"arm64": 0, "x86_64": 1, "riscv64": 3}[isa]

            def inspect_changed(context, offset):
                change(probe, altered, context, offset)
                return linked.inspect(altered, os_name, isa, NM, children)

            if inspect_changed(raw, 0) == baseline:
                raise ValueError(f"{profile}: wrapper code mutation escaped the exact image")
            for site in receipt["call_sites"]:
                rejects(lambda: inspect_changed(raw, site + displacement),
                        "wrong child call targets")
            for child in (linked.addition, linked.addition.double):
                _, code = linked.common.region(os_name, probe, isa, child.LEAF, child.SIZES[isa], NM)
                rejects(lambda: inspect_changed(code, 0), f"{child.LEAF} differs")
            addr, _ = linked.common.region(os_name, probe, isa, "crypto_bls_g2_mul", linked.SIZES[isa], NM)
            pool = addr + receipt["literal_delta"]
            context = linked.addition.double.power.data_at(probe, os_name, isa, pool - 320, 640)
            rejects(lambda: inspect_changed(context, 320),
                    "invalid infinity literal" if isa == "riscv64" else "invalid Montgomery one")
            if isa == "riscv64":
                suffix = bytes.fromhex(receipt["return_fetch_suffix"])
                rejects(lambda: inspect_changed(raw + suffix, len(raw)), "G2 compressed return fetch suffix differs")
            print(f"PASS {profile} rejected G2 scalar multiplication image, calls and child mutations", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

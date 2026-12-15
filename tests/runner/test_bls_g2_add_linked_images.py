#!/usr/bin/env python3
"""Exercise byte-level rejections for the G2 addition image and its linked dependencies."""

import argparse
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_add_linked_images as linked

NM, OBJDUMP = "llvm-nm", "llvm-objdump"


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


def reject_rv_relocations(build, changed, model):
    source = build / "linux-riscv64" / linked.MEMBER
    entry = linked.BINDER.symbol(source, NM, leaf=linked.LEAF)[0]
    raw = source.read_bytes()
    header = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    fixes = {}
    for i in range(header[11]):
        _, kind, _, _, offset, size, _, _, _, stride = struct.unpack_from(
            "<IIQQQQIIQQ", raw, header[5] + i * header[10])
        if kind != 4:
            continue
        for pos in range(offset, offset + size, stride):
            address, info, _ = struct.unpack_from("<QQq", raw, pos)
            if entry <= address < entry + linked.SIZES["riscv64"] + 4 * len(linked.CALL_ORDER):
                fixes[address - entry, info & 0xFFFFFFFF] = (pos + 8, info)
    original = [fixes[site + index * 4, 19] for index, site in enumerate(model[1])]
    for pos, info in original:
        data = bytearray(raw)
        struct.pack_into("<Q", data, pos, next(wrong for _, wrong in original if wrong != info))
        changed.write_bytes(data)
        rejects(lambda: linked.object_provenance(changed, "linux", "riscv64", *model[:2], NM, OBJDUMP),
                "unexpected call relocation")


def check(build, root):
    profiles = linked.check(build, NM, root)
    with TemporaryDirectory(prefix="bls-g2-add-mutations-") as temp:
        scratch = Path(temp)
        altered = scratch / "changed-image"
        for profile, receipt in sorted(profiles.items()):
            platform = profile.removesuffix("-sha")
            accelerated = profile != platform
            os_name, isa = platform.split("-", 1)
            archive = build / platform / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            probe = scratch / profile
            exported = ("_" if os_name == "macos" else "") + linked.EXPORTED
            linked.relink(isa, os_name, archive, probe, exported, "ld.lld", "lld-link", "ld64.lld")
            children = receipt[linked.double.LEAF]
            baseline = linked.inspect(probe, os_name, isa, children, NM, OBJDUMP)
            _, raw = linked.region(os_name, probe, isa, linked.LEAF, linked.SIZES[isa], NM)
            displacement = {"arm64": 0, "x86_64": 1, "riscv64": 3}[isa]

            def inspect_changed(context, offset):
                change(probe, altered, context, offset)
                return linked.inspect(altered, os_name, isa, children, NM, OBJDUMP)

            if inspect_changed(raw, 0) == baseline:
                raise ValueError(f"{profile}: wrapper code mutation escaped the exact image")
            for site in receipt["call_sites"]:
                rejects(lambda: inspect_changed(raw, site + displacement),
                        "unexpected ordered G2 addition callees")
            for caller, (count, sizes) in linked.CALLERS.items():
                _, parent = linked.caller_region(probe, os_name, isa, caller, sizes[isa], NM)
                for site, setup in receipt["caller_sites"][caller]:
                    rejects(lambda: inspect_changed(parent, site + displacement),
                            f"expected {count} calls to {linked.LEAF} in {caller}")
                    start = site + (5 if isa == "x86_64" else 4) - len(bytes.fromhex(setup))
                    if inspect_changed(parent, start) == baseline:
                        raise ValueError(f"{profile}: {caller} setup mutation escaped the exact image")
            for child, _, sizes in linked.double.CHILDREN:
                _, code = linked.region(os_name, probe, isa, child.LEAF, sizes[isa], NM)
                rejects(lambda: inspect_changed(code, 0), f"{child.LEAF} differs")
            child = linked.double
            _, code = linked.region(os_name, probe, isa, child.LEAF, child.SIZES[isa], NM)
            rejects(lambda: inspect_changed(code, 0), "G2 doubling differs")
            addr, _ = linked.region(os_name, probe, isa, linked.LEAF, linked.SIZES[isa], NM)
            pool = addr + receipt["one_delta"]
            context = child.power.data_at(probe, os_name, isa, pool - 320, 512)
            rejects(lambda: inspect_changed(context, 320), "Montgomery one differs")
            if isa == "riscv64":
                suffix = bytes.fromhex(receipt["return_fetch_suffix"])
                rejects(lambda: inspect_changed(raw + suffix, len(raw)), "wrong G2 addition return fetch suffix")
                reject_rv_relocations(build, scratch / "changed.o", baseline)
            print(f"PASS {profile} rejected G2 addition image, calls and child mutations", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

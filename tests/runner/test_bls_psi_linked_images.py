#!/usr/bin/env python3
"""Reject altered linked Psi instructions, callees, literals and relocations."""
import argparse
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_psi_linked_images as linked


def reject_relocation(build, probe, evidence):
    folder = build / "linux-riscv64"
    elf = folder / "runner"
    nm, objdump = "llvm-nm", "llvm-objdump"
    start, raw = linked.region("linux", elf, "riscv64", linked.LEAF, linked.SIZES["riscv64"], nm)
    code = linked.chunks(elf, start, raw, "riscv64", objdump)
    sites = evidence["call_sites"]
    source = folder / linked.fp_mul.MEMBER
    entry = linked.find_local(source, linked.LEAF, nm, len(raw) + 4 * len(linked.CALLS))
    data = bytearray(source.read_bytes())
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    changed = 0
    for i in range(header[11]):
        _, kind, _, _, offset, size, _, _, _, stride = struct.unpack_from(
            "<IIQQQQIIQQ", data, header[5] + i * header[10])
        if kind == 4:
            for pos in range(offset, offset + size, stride):
                address, info, _ = struct.unpack_from("<QQq", data, pos)
                if address == entry + sites[0] and info & 0xFFFFFFFF == 19:
                    struct.pack_into("<Q", data, pos + 8, info - 1)
                    changed += 1
    if changed != 1:
        raise ValueError("could not locate the Psi affine relocation")
    altered = probe / "changed.o"
    altered.write_bytes(data)
    model = (code, sites, evidence["callee_deltas"], evidence["constants"], None)
    try:
        linked.verify_object(altered, "linux", "riscv64", model, nm, objdump)
    except ValueError as error:
        if "incorrect child relocation" not in str(error):
            raise
    else:
        raise ValueError("altered affine relocation accepted")
    print("PASS rejected affine relocation", flush=True)


def reject_image_change(probe, scratch, os_name, isa, profile, children, label,
                        address, context, byte, expected):
    data = bytearray(probe.read_bytes())
    first = data.find(context)
    if first < 0 or data.find(context, first + 1) >= 0:
        raise ValueError(f"{profile}: ambiguous mutation bytes at {address:#x}")
    data[first + byte] ^= 1
    changed = scratch / "changed-image"
    changed.write_bytes(data)
    try:
        actual = linked.inspect(changed, os_name, isa, children, "llvm-nm", "llvm-objdump")
    except ValueError as error:
        if expected is not None and expected not in str(error):
            raise
    else:
        if expected is not None:
            raise ValueError(f"{profile}: altered {label} accepted")
        baseline = linked.inspect(probe, os_name, isa, children, "llvm-nm", "llvm-objdump")
        if actual == baseline:
            raise ValueError(f"{profile}: altered {label} accepted")
    print(f"PASS {profile} rejected {label}", flush=True)


def check(build, root):
    nm = "llvm-nm"
    reports = linked.check(build, nm, root)
    with TemporaryDirectory(prefix="bls-psi-mutations-") as temp:
        scratch = Path(temp)
        reject_relocation(build, scratch, reports["linux-riscv64"])
        for profile, receipt in sorted(reports.items()):
            platform = profile.removesuffix("-sha")
            accelerated = profile != platform
            os_name, isa = platform.split("-", 1)
            archive = build / platform / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
            probe = scratch / profile
            symbol = ("_" if os_name == "macos" else "") + linked.fp_mul.EXPORTED
            linked.relink(isa, os_name, archive, probe, symbol, "ld.lld", "lld-link", "ld64.lld")
            children = {child: receipt[linked.NAMES[child]] for child, _, _ in linked.CHILDREN}
            address, code = linked.region(os_name, probe, isa, linked.LEAF, linked.SIZES[isa], nm)
            parent, parent_code = linked.region(os_name, probe, isa, linked.CALLER, linked.CALLER_SIZES[isa], nm)
            # Change the call displacement while preserving the opcode.
            displacement = {"arm64": 0, "x86_64": 1, "riscv64": 3}[isa]
            def reject(label, start, raw, byte, reason):
                reject_image_change(
                    probe, scratch, os_name, isa, profile, children, label, start, raw, byte, reason
                )

            reject("wrapper instruction", address, code, 0, None)
            reject("incoming clear-cofactor call", parent, parent_code,
                   receipt["clear_cofactor"][1] + displacement, "clear-cofactor Psi call differs")
            for i, site in enumerate(receipt["call_sites"]):
                reject(f"outgoing call {i}", address, code, site + displacement, "ordered Psi child calls differ")
            for i, ((_, delta), (raw, name)) in enumerate(zip(receipt["constants"], linked.CONSTANTS, strict=True)):
                literal = address + delta + linked.constant_addend(isa, i)
                # Montgomery one is shared by several records. Include its
                # surrounding record, anchored at this linked address.
                before = min(literal - address, 64) if literal > address else 64
                context = linked.power.data_at(probe, os_name, isa, literal - before, before + len(raw))
                reject(name, literal, context, before, f"{name} differs")
            for child, _, sizes in linked.CHILDREN:
                symbol = linked.NAMES[child]
                child_entry, raw = linked.region(os_name, probe, isa, symbol, sizes[isa], nm)
                reject(symbol, child_entry, raw, 0, f"{symbol} differs")
            if isa == "riscv64":
                suffix = bytes.fromhex(receipt["return_fetch_suffix"])
                reject("return fetch suffix", address, code + suffix, len(code), None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

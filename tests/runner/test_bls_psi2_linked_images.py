#!/usr/bin/env python3
"""Reject altered linked Psi2 instructions, callees, literals and relocations."""
import argparse
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_psi2_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject_relocation(build, probe, evidence):
    folder = build / "linux-riscv64"
    elf = folder / "runner"
    nm, objdump = "llvm-nm", "llvm-objdump"
    start, raw = linked.region("linux", elf, "riscv64", linked.LEAF, linked.SIZES["riscv64"], nm)
    code = linked.chunks(elf, start, raw, "riscv64", objdump)
    sites = evidence["call_sites"]
    source = folder / linked.fp_mul.MEMBER
    entry = linked.find_local(source, linked.LEAF, nm, len(raw) + 4 * len(sites))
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
        raise ValueError("could not locate the Psi2 affine relocation")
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


def check(build, root):
    nm = "llvm-nm"
    reports = linked.check(build, nm, root)
    arm = reports["linux-arm64"]
    fast = reports["linux-x86_64-sha"]
    changes = (
        ("x86_64", True, "accelerated scale call", linked.LEAF, linked.SIZES, fast["call_sites"][1] + 1),
        ("x86_64", True, "accelerated negation call", linked.LEAF, linked.SIZES, fast["call_sites"][2] + 1),
        ("arm64", False, "wrapper instruction", linked.LEAF, linked.SIZES, 0),
        ("arm64", False, "scalar constant", linked.LEAF, linked.SIZES, arm["constants"][0][1]),
        ("arm64", False, "Montgomery one", linked.LEAF, linked.SIZES,
         arm["constants"][1][1] + linked.constant_addend("arm64", 1)),
        ("riscv64", False, "return fetch suffix", linked.LEAF, linked.SIZES, linked.SIZES["riscv64"]),
        ("x86_64", True, "scalar multiplication child", linked.multiply.LEAF, linked.multiply.SIZES, 0),
        ("arm64", False, "Fp2 negation child", linked.negate.LEAF, linked.negate.SIZES, 0),
        ("riscv64", False, "affine child", linked.affine.ENTRY, linked.affine.SIZES, 0),
    )
    with TemporaryDirectory(prefix="bls-psi2-mutations-") as scratch:
        probe = Path(scratch)
        reject_relocation(build, probe, reports["linux-riscv64"])
        for target in {name.removesuffix("-sha") for name in reports}:
            (probe / target).mkdir()
            for file in (build / target).iterdir():
                if file.is_file():
                    os.symlink(file.resolve(), probe / target / file.name)
        for isa, accelerated, label, symbol, sizes, offset in changes:
            folder = "linux-" + isa
            runner = "runner-sha" if accelerated else "runner"
            original = build / folder / runner
            changed = probe / folder / runner
            address, _ = linked.region("linux", original, isa, symbol, sizes[isa], nm)
            data = bytearray(original.read_bytes())
            data[position(data, address + offset)] ^= 1
            changed.unlink()
            changed.write_bytes(data)
            try:
                linked.check(probe, nm, root)
            except ValueError as error:
                if "differs" not in str(error) and "different" not in str(error) and "unexpected calls from" not in str(error) and "wrong Psi2" not in str(error) and "incorrect Montgomery-one record" not in str(error) and "differ from" not in str(error):
                    raise
            else:
                raise ValueError(f"altered {label} accepted")
            finally:
                changed.unlink()
                os.symlink(original.resolve(), changed)
            print(f"PASS rejected {label}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

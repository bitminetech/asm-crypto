#!/usr/bin/env python3
"""Reject altered G2 compression instructions, nested images and return fetch bytes."""
import argparse
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_compress_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def reject_relocation(build, probe):
    folder = build / "linux-riscv64"
    wrapper, raw = linked.entry_region(folder / "runner", "linux", "riscv64", "llvm-nm")
    instructions = linked.chunks(folder / "runner", wrapper, raw, "riscv64", "llvm-objdump")
    sites = [site for site, _ in linked.calls(instructions, wrapper, "riscv64")]
    obj = folder / linked.MEMBER
    entry = linked.object_entry(obj, "llvm-nm")
    data = bytearray(obj.read_bytes())
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    matches = 0
    for index in range(header[11]):
        section = header[5] + index * header[10]
        _, kind, _, _, offset, size, _, _, _, stride = struct.unpack_from("<IIQQQQIIQQ", data, section)
        if kind == 4:  # SHT_RELA
            for position in range(offset, offset + size, stride):
                relative, info, _ = struct.unpack_from("<QQq", data, position)
                if relative == entry + sites[0] and info & 0xFFFFFFFF == 19:  # R_RISCV_CALL_PLT
                    struct.pack_into("<Q", data, position + 8, info - 1)
                    matches += 1
    if matches != 1:
        raise ValueError("expected exactly one affine call relocation")
    altered = probe / "replaced-relocation.o"
    altered.write_bytes(data)
    try:
        linked.check_relocations(altered, "linux", "riscv64", instructions, sites, "llvm-nm", "llvm-objdump")
    except ValueError as error:
        if "unexpected G2 compression relocations" not in str(error):
            raise
    else:
        raise ValueError("replacement ELF call relocation accepted")
    print("PASS rejected replacement ELF call relocation", flush=True)


def check(build, root):
    nm = "llvm-nm"
    targets = linked.check(build, nm, root)
    fast = targets["linux-x86_64-sha"]
    sign = fast[linked.sign.LEAF]["fp_sign"]
    mutations = (
        ("x86_64", True, "first serialization call", linked.ENTRY, linked.SIZES,
         fast["call_sites"][1] + 1, "unexpected G2 compression call targets"),
        ("x86_64", True, "second serialization call", linked.ENTRY, linked.SIZES,
         fast["call_sites"][2] + 1, "unexpected G2 compression call targets"),
        ("arm64", False, "wrapper byte", linked.ENTRY, linked.SIZES, 0,
         "runner differs from the checked code"),
        ("riscv64", False, "return fetch suffix", linked.ENTRY, linked.SIZES,
         linked.SIZES["riscv64"], "runner differs from the checked code"),
        ("x86_64", True, "accelerated sign constant", linked.sign.sign.LEAF,
         linked.sign.sign.SIZES, sign["modulus_delta"], "modulus"),
        ("arm64", False, "serialization child", linked.encode.LEAF, linked.encode.SIZES,
         0, "runner differs"),
        ("riscv64", False, "affine child", linked.affine.ENTRY, linked.affine.SIZES,
         0, "production calls differ"),
    )
    with TemporaryDirectory(prefix="g2-compress-mutations-") as scratch:
        probe = Path(scratch)
        reject_relocation(build, probe)
        for target in {name.removesuffix("-sha") for name in targets}:
            (probe / target).mkdir()
            for path in (build / target).iterdir():
                if path.is_file():
                    os.symlink(path.resolve(), probe / target / path.name)
        for isa, sha, label, symbol, sizes, offset, diagnostic in mutations:
            platform = f"linux-{isa}"
            runner = "runner-sha" if sha else "runner"
            original = build / platform / runner
            altered = probe / platform / runner
            if symbol == linked.ENTRY:
                address, _ = linked.entry_region(original, "linux", isa, nm)
            else:
                address, _ = linked.region("linux", original, isa, symbol, sizes[isa], nm)
            data = bytearray(original.read_bytes())
            data[position(data, address + offset)] ^= 1
            altered.unlink()
            altered.write_bytes(data)
            try:
                linked.check(probe, nm, root)
            except ValueError as error:
                if diagnostic not in str(error):
                    raise
            else:
                raise ValueError(f"{label} mutation accepted")
            finally:
                altered.unlink()
                os.symlink(original.resolve(), altered)
            print(f"PASS rejected {label}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

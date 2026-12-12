#!/usr/bin/env python3
"""Check that linked validation gates, child calls and Sail fetch bytes are bound."""
import argparse
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_key_validate_point_linked_images as key
from test_kzg_blob_to_poly_linked_mutations import rejects


def mutate_instruction(source, target, address):
    data = bytearray(source.read_bytes())
    key.require(data[:6] == b"\x7fELF\x02\x01", f"{source}: expected little-endian ELF64")
    header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    key.require(header[8] == 56, f"{source}: unexpected ELF program header width")
    locations = []
    for index in range(header[9]):
        kind, flags, offset, vaddr, _, extent, _, _ = struct.unpack_from(
            "<IIQQQQQQ", data, header[4] + index * header[8]
        )
        if kind == 1 and flags & 7 == 5 and vaddr <= address < vaddr + extent:
            locations.append(offset + address - vaddr)
    key.require(len(locations) == 1, f"{source}: ambiguous executable address {address:#x}")
    data[locations[0]] ^= 1
    target.write_bytes(data)


def require_image(path, isa, expected):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    key.require(actual == expected, f"{path}: key validation wrapper image differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="bls-key-validate-point-mutations-") as scratch:
        for isa, fast, gate, call_delta in (
            ("arm64", False, 100, 0),
            ("arm64", True, 100, 0),
            ("x86_64", False, 95, 1),
            ("x86_64", True, 95, 1),
            ("riscv64", False, 67, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
            offset = key.BINDER.symbol(runner, "llvm-nm", leaf=key.LEAF, elf=True)[0]
            changes = [("infinity gate", gate, "wrapper image differs")]
            changes.extend((name, site + call_delta, "unexpected BLS key validation call targets")
                           for name, site in zip(("parser call", "subgroup call"), model[1]))
            if isa == "riscv64":
                changes.append(("Sail fetch suffix", key.SIZES[isa], "wrapper image differs"))
            for name, index, reason in changes:
                changed = Path(scratch) / f"{profile}-{index}"
                mutate_instruction(runner, changed, offset + index)
                rejects(lambda: require_image(changed, isa, model), reason)
                print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

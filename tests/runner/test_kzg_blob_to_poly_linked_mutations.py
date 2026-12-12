#!/usr/bin/env python3
"""Reject changed pointer loads, child calls and compressed return fetch bytes."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_kzg_blob_to_poly_linked_images as blob

NM = "llvm-nm"
OBJDUMP = "llvm-objdump"
COUNT_LOAD = {"arm64": 0x24, "x86_64": 0x16, "riscv64": 0x20}


def mutate_text(src, dst, offset):
    text = bytes(blob.object_text(OBJDUMP, src, ".text"))
    data = bytearray(src.read_bytes())
    start = data.find(text)
    if start < 0 or data.find(text, start + 1) >= 0:
        raise ValueError(f"{src}: expected one exact ELF text section")
    data[start + offset] ^= 1
    dst.write_bytes(data)


def rejects(verify, expected):
    try:
        verify()
    except ValueError as error:
        if expected not in str(error):
            raise
    else:
        raise AssertionError(f"mutation was accepted; expected {expected!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=blob.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="blob-to-poly-mutations-") as directory:
        scratch = Path(directory)
        for isa, (_, size, call) in blob.LAYOUT.items():
            folder = args.build / f"linux-{isa}"
            source = folder / "bls12381.o"
            raw_size = size + (4 if isa == "riscv64" else 0)
            raw = blob.pow_images.find_local(source, blob.ENTRY, NM, raw_size)
            runner = folder / "runner"
            linked = blob.pow_images.find_local(runner, blob.ENTRY, NM, size)
            code = blob.pow_images.code_at(runner, "linux", isa, linked, size, blob.ENTRY)

            for name, offset, expected in (
                ("count-load", COUNT_LOAD[isa], "unexpected linked change" if isa == "riscv64" else "instruction bytes differ"),
                ("parser-call", call + int(isa == "x86_64"), "unexpected raw parser call" if isa == "riscv64" else "instruction bytes differ"),
            ):
                changed = scratch / f"{isa}-{name}.o"
                mutate_text(source, changed, raw + offset)
                rejects(lambda: blob.object_provenance(changed, "linux", isa, code, NM, OBJDUMP), expected)
                print(f"PASS rejected {isa} {name} mutation")

            if isa == "riscv64":
                changed = scratch / "riscv64-return-fetch.o"
                mutate_text(source, changed, raw + raw_size)
                rejects(lambda: blob.object_provenance(changed, "linux", isa, code, NM, OBJDUMP),
                        "unexpected compressed-return fetch suffix")
                print("PASS rejected riscv64 compressed-return fetch mutation")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reject mutations of both argument sequences and both calls in the exported decoder."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_secp256k1_projective_linked_images import (
    ROOT, SIZES, elf_executable_bytes, entry_symbol, public_entry, validate_public_image,
)


def check(build):
    source = (ROOT / "lean/Models/Secp256k1DecompressImage.lean").read_text()
    sites = {"arm64": ((44, 48), (60, 64)), "x86_64": ((26, 30), (46, 52)),
             "riscv64": ((34, 39), (46, 51))}

    def verify(isa):
        path = build / ("linux-" + isa) / "runner"
        size = SIZES["decompress"][isa]
        entry = public_entry(path, "linux", "llvm-nm", size, symbol=entry_symbol("decompress"))
        image = elf_executable_bytes(path, entry, size)
        validate_public_image(source, isa, image)
        for setup, target in sites[isa]:
            for index in (setup, target):
                changed = bytearray(image)
                changed[index] ^= 1
                try:
                    validate_public_image(source, isa, changed)
                except ValueError:
                    continue
                raise ValueError(f"{isa}: accepted mutation at {index}")
        return f"{isa}: rejected 2 setup and 2 target mutations"

    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(verify, sorted(sites)):
            print(result)


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"))

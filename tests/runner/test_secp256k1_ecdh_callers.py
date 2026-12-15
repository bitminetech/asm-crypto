#!/usr/bin/env python3
"""Reject mutations to the setup and target of all three calls in ECDH."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_secp256k1_projective_linked_images import (
    ROOT, SIZES, elf_executable_bytes, entry_symbol, public_entry, validate_public_image,
)


def check(build):
    source = (ROOT / "lean/Models/Secp256k1ECDHImage.lean").read_text()
    sites = {"arm64": ((48, 52), (156, 160), (168, 172)),
             "x86_64": ((30, 35), (175, 180), (196, 201)),
             "riscv64": ((34, 39), (452, 457), (460, 465))}

    def verify(isa):
        path = build / ("linux-" + isa) / "runner"
        size = SIZES["ecdh"][isa]
        entry = public_entry(path, "linux", "llvm-nm", size, symbol=entry_symbol("ecdh"))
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
        return f"{isa}: rejected 3 setup and 3 target mutations"

    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(verify, sorted(sites)):
            print(result)


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "build"))

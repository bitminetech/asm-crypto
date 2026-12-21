#!/usr/bin/env python3
"""Regression tests for the KZG image checks using private copies of built Linux runners."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_kzg_batch_linked_images as images
from kzg_batch_provenance import literals


def altered(data, address, mask):
    """Change one byte in an ELF executable mapping."""
    phoff, = struct.unpack_from("<Q", data, 32)
    size, count = struct.unpack_from("<HH", data, 54)
    offsets = []
    for i in range(count):
        kind, flags, offset, base, _, length = struct.unpack_from("<IIQQQQ", data, phoff + size*i)
        if kind == 1 and flags & 7 == 5 and base <= address < base + length:
            offsets.append(offset + address - base)
    index, = offsets
    copy = bytearray(data)
    copy[index] ^= mask
    return copy


def rejects(part, run):
    try:
        run()
    except ValueError as err:
        if part not in str(err):
            raise
    else:
        raise ValueError(f"checker accepted altered image, expected {part}")


def check(isa, stems):
    target = "linux-" + isa
    directory = images.ROOT / "build" / target
    runner = directory / "runner"
    symbols = images.nm(runner)
    data = runner.read_bytes()
    tests = 0
    with TemporaryDirectory() as tmp:
        copied = Path(tmp) / "runner"
        for stem in stems:
            leaf = images.ENTRIES[stem][0]
            code, info = images.inspect(runner, "linux", isa, stem, symbols)
            member = directory / "bls12381.o"
            images.provenance(member, "linux", isa, leaf, stem, code, info)
            base = info["entry"]
            # A non-relocated instruction must survive the object comparison.
            changed = list(code)
            changed[0] = changed[0][:-1] + bytes([changed[0][-1] ^ 1])
            rejects("differs outside checked relocations",
                    lambda: images.provenance(member, "linux", isa, leaf, stem, changed, info))
            # Keep the opcode and instruction length while changing the relative destination.
            site = info["calls"][0][0]
            byte = {"x86_64": 1, "arm64": 0, "riscv64": 3}[isa]
            copied.write_bytes(altered(data, base + site + byte, 1))
            rejects("call graph differs", lambda: images.inspect(copied, "linux", isa, stem, symbols))
            # A correct address cannot compensate for an incorrect constant.
            _, _, skip, _ = next(literals(isa, stem))
            copied.write_bytes(altered(data, base + info["literal_deltas"][0] + skip, 1))
            rejects("literal at", lambda: images.inspect(copied, "linux", isa, stem, symbols))
            tests += 3
        callee = images.ENTRIES[stems[0]][2].split()[0]
        child = "crypto_" + callee
        copied.write_bytes(altered(data, symbols[child][0], 1))
        rejects(f"{callee} differs from callee model",
                lambda: images.check_callees(copied, "linux", isa, target, "runner", symbols, stems=stems))
    return f"{target} rejected {tests+1} altered KZG bindings"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stem", choices=tuple(images.ENTRIES))
    args = parser.parse_args()
    stems = (args.stem,) if args.stem else tuple(images.ENTRIES)
    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(lambda isa: check(isa, stems), images.ISAS):
            print(result)

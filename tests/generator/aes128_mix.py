#!/usr/bin/env python3
"""Generate AES round-stage vectors for the direct native ABI probe."""
import argparse
import random
from pathlib import Path


def planes(blocks):
    lanes = b"".join(blocks)
    return b"".join(
        sum(((byte >> bit) & 1) << lane for lane, byte in enumerate(lanes)).to_bytes(8, "little")
        for bit in range(8)
    )


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & 0x100:
            a ^= 0x11B
        b >>= 1
    return product


def round_stage(block, key, columns):
    shifted = [block[4 * ((column + row) % 4) + row] for column in range(4) for row in range(4)]
    if columns:
        matrix = ((2, 3, 1, 1), (1, 2, 3, 1), (1, 1, 2, 3), (3, 1, 1, 2))
        mixed = []
        for column in range(4):
            a, b, c, d = shifted[column * 4:column * 4 + 4]
            for i, j, k, l in matrix:
                mixed.append(multiply(a, i) ^ multiply(b, j) ^ multiply(c, k) ^ multiply(d, l))
        shifted = mixed
    return bytes(a ^ b for a, b in zip(shifted, key))


def record(stream, blocks, keys, selector, expected):
    stream.write(selector.to_bytes(8, "little") + planes(blocks) + planes(keys) + planes(expected))


def rotate_columns(block):
    return [block[offset:] + block[:offset] for offset in range(0, 16, 4)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    # First round in FIPS 197 (2001), Appendix B, in AES column order.
    sub_bytes = bytes.fromhex("d42711aee0bf98f1b8b45de51e415230")
    shift_rows = bytes.fromhex("d4bf5d30e0b452aeb84111f11e2798e5")
    round_key = bytes.fromhex("a0fafe1788542cb123a339392a6c7605")
    after_key = bytes.fromhex("a49c7ff2689f352b6b5bea43026a5049")
    blocks = rotate_columns(sub_bytes)
    keys = rotate_columns(round_key)
    skip = rotate_columns(bytes(a ^ b for a, b in zip(shift_rows, round_key)))
    full = rotate_columns(after_key)
    with (args.output / "aes-mix-fips.bin").open("wb") as stream:
        for selector, expected in ((0, skip), (1, full), (0x8000000000000000, full)):
            assert [round_stage(block, key, selector) for block, key in zip(blocks, keys)] == expected
            record(stream, blocks, keys, selector, expected)

    rng = random.Random(0x197128)
    with (args.output / "aes-mix-independent.bin").open("wb") as stream:
        for i in range(1280):
            if i < 1024:
                single = (1 << (i % 512)).to_bytes(64, "little")
                data, round_keys = (single, bytes(64)) if i < 512 else (bytes(64), single)
            else:
                data, round_keys = rng.randbytes(64), rng.randbytes(64)
            blocks = [data[j:j + 16] for j in range(0, 64, 16)]
            keys = [round_keys[j:j + 16] for j in range(0, 64, 16)]
            for selector in (0, 1, 2, 0xFFFFFFFFFFFFFFFF):
                record(stream, blocks, keys, selector,
                       [round_stage(block, key, selector) for block, key in zip(blocks, keys)])


if __name__ == "__main__":
    main()

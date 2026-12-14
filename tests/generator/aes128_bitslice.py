#!/usr/bin/env python3
"""Generate AES bitslice layout vectors for the native ABI probe."""
import argparse
import random
from pathlib import Path


def planes(blocks):
    return b"".join(
        sum(((byte >> bit) & 1) << lane for lane, byte in enumerate(blocks)).to_bytes(8, "little")
        for bit in range(8)
    )


def records(output, blocks, packed):
    for mode, before, after in ((0, blocks, packed), (1, packed, blocks), (0x8000000000000000, packed, blocks)):
        output.write(mode.to_bytes(8, "little") + before + after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    # FIPS 197 (2001), Appendix B: input, initial AddRoundKey, first
    # SubBytes and first ShiftRows, each in the standard column order.
    official = bytes.fromhex(
        "3243f6a8885a308d313198a2e0370734"
        "193de3bea0f4e22b9ac68d2ae9f84808"
        "d42711aee0bf98f1b8b45de51e415230"
        "d4bf5d30e0b452aeb84111f11e2798e5"
    )
    with (args.output / "aes-bitslice-fips.bin").open("wb") as output:
        for rotation in range(0, 64, 16):
            blocks = official[rotation:] + official[:rotation]
            records(output, blocks, planes(blocks))

    with (args.output / "aes-bitslice-independent.bin").open("wb") as output:
        # The permutation on each single-bit input is independent of the
        # multi-lane packing calculation above.
        for source_bit in range(512):
            lane, bit = divmod(source_bit, 8)
            blocks = (1 << source_bit).to_bytes(64, "little")
            packed = (1 << (64 * bit + lane)).to_bytes(64, "little")
            records(output, blocks, packed)
        rng = random.Random(0x128197)
        for blocks in (bytes(64), bytes([255]) * 64, *(rng.randbytes(64) for _ in range(256))):
            records(output, blocks, planes(blocks))


if __name__ == "__main__":
    main()

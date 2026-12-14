#!/usr/bin/env python3
"""Generate FIPS 197 and independent AES-128 key-schedule test records."""

import argparse
from pathlib import Path
import random


def multiply(a, b):
    product = 0
    for bit in range(8):
        if b >> bit & 1:
            product ^= a
        a = (a << 1) ^ (0x11B if a & 0x80 else 0)
    return product


def substitute(value):
    inverse = next((i for i in range(1, 256) if multiply(value, i) == 1), 0)
    return (
        inverse ^ 0x63
        ^ ((inverse << 1) | (inverse >> 7))
        ^ ((inverse << 2) | (inverse >> 6))
        ^ ((inverse << 3) | (inverse >> 5))
        ^ ((inverse << 4) | (inverse >> 4))
    ) & 255


def expand(key, sbox):
    words = [key[i:i + 4] for i in range(0, 16, 4)]
    rcon = 1
    for i in range(4, 44):
        word = words[-1]
        if i % 4 == 0:
            rotated = [sbox[b] for b in word[1:] + word[:1]]
            rotated[0] ^= rcon
            rcon = multiply(rcon, 2)
            word = rotated
        words.append(bytes(old ^ new for old, new in zip(words[i - 4], word)))
    return b"".join(words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    # FIPS 197, updated May 2023, Appendix A.1. The first 16 bytes are round key zero.
    known = bytes.fromhex("""
        2b7e151628aed2a6abf7158809cf4f3c
        a0fafe1788542cb123a339392a6c7605
        f2c295f27a96b9435935807a7359f67f
        3d80477d4716fe3e1e237e446d7a883b
        ef44a541a8525b7fb671253bdb0bad00
        d4d1c6f87c839d87caf2b8bc11f915bc
        6d88a37a110b3efddbf98641ca0093fd
        4e54f70e5f5fc9f384a64fb24ea6dc4f
        ead27321b58dbad2312bf5607f8d292f
        ac7766f319fadc2128d12941575c006e
        d014f9a8c9ee2589e13f0cc8b6630ca6
    """)
    sbox = bytes(substitute(i) for i in range(256))
    assert expand(known[:16], sbox) == known
    (args.output / "aes-expand-fips.bin").write_bytes(known)

    rng = random.Random(0x197A1)
    with (args.output / "aes-expand-independent.bin").open("wb") as stream:
        keys = [bytes(16), b"\xff" * 16]
        keys += [(1 << bit).to_bytes(16, "little") for bit in range(128)]
        keys += [rng.randbytes(16) for _ in range(256)]
        for key in keys:
            stream.write(expand(key, sbox))


if __name__ == "__main__":
    main()

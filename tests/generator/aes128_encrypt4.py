#!/usr/bin/env python3
"""Generate NIST and independent four-block AES-128 test records."""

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


def encrypt(s, keys, sbox):
    state = [x ^ y for x, y in zip(s, keys)]
    for rnd in range(1, 11):
        state = [sbox[state[(column + row) % 4 * 4 + row]] for column in range(4) for row in range(4)]
        if rnd < 10:
            for start in range(0, 16, 4):
                a, b, c, d = state[start:start + 4]
                total = a ^ b ^ c ^ d
                state[start:start + 4] = [
                    total ^ x ^ multiply(2, x ^ y) for x, y in ((a, b), (b, c), (c, d), (d, a))
                ]
        state = [x ^ y for x, y in zip(state, keys[16 * rnd:])]
    return bytes(state)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    out = parser.parse_args().output
    out.mkdir(parents=True, exist_ok=True)
    sbox = bytes(substitute(i) for i in range(256))

    def record(keys, data, known=None):
        result = b"".join(encrypt(data[i:i+16], keys, sbox) for i in range(0, 64, 16))
        if known is not None and result != known:
            raise ValueError("independent AES disagrees with NIST")
        return keys + data + result

    # NIST SP 800-38A F.1.1 and FIPS 197, AES-128 example.
    with (out / "aes-encrypt4-nist.bin").open("wb") as stream:
        stream.write(record(
            expand(bytes.fromhex("2b7e151628aed2a6abf7158809cf4f3c"), sbox),
            bytes.fromhex("6bc1bee22e409f96e93d7e117393172a ae2d8a571e03ac9c9eb76fac45af8e51 "
                          "30c81c46a35ce411e5fbc1191a0a52ef f69f2445df4f9b17ad2b417be66c3710"),
            bytes.fromhex("3ad77bb40d7a3660a89ecaf32466ef97 f5d3d58503b9699de785895a96fdbaaf "
                          "43b1cd7f598ece23881b00e3ed030688 7b0c785e27e8ad3f8223207104725dd4")))
        stream.write(record(expand(bytes(range(16)), sbox),
                            bytes.fromhex("00112233445566778899aabbccddeeff") * 4,
                            bytes.fromhex("69c4e0d86a7b0430d8cdb78070b4c55a") * 4))

    rng = random.Random(0xAE514)
    with (out / "aes-encrypt4-independent.bin").open("wb") as stream:
        keys = expand(bytes(16), sbox)
        stream.write(record(keys, bytes(64)))
        stream.write(record(expand(bytes([255]) * 16, sbox), bytes([255]) * 64))
        for bit in range(512):
            stream.write(record(keys, (1 << bit).to_bytes(64, "little")))
        for _ in range(128):
            stream.write(record(expand(rng.randbytes(16), sbox), rng.randbytes(64)))
            # The native routine accepts arbitrary sets of eleven round keys.
            stream.write(record(rng.randbytes(176), rng.randbytes(64)))


if __name__ == "__main__":
    main()

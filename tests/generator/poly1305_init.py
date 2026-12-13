"""Poly1305 initialization cases encoded as little-endian key and state bytes."""
import random
import struct

CLAMP = 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF


def state(key):
    r = int.from_bytes(key[:16], "little") & CLAMP
    low = r & ((1 << 64) - 1)
    high = r >> 64
    return struct.pack("<6Q", 0, 0, 0, low, high, 5 * high // 4) + key[16:]


def vectors():
    rng = random.Random(1305)
    keys = [bytes(32), bytes([255] * 32), bytes(range(32)), bytes(range(31, -1, -1))]
    keys.extend((1 << bit).to_bytes(32, "little") for bit in range(256))
    keys.extend(rng.getrandbits(256).to_bytes(32, "little") for _ in range(64))
    yield from ((key, state(key)) for key in keys)

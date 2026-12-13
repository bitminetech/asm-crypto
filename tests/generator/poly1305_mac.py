"""Generate independent Poly1305 expectations using the RFC 8439 integer algorithm."""
import random

DIRECT_CASES = 208


def tag(key, data):
    multiplier = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    addend = int.from_bytes(key[16:], "little")
    accumulator = 0
    for offset in range(0, len(data), 16):
        block = data[offset:offset + 16]
        accumulator = ((accumulator + int.from_bytes(block + b"\x01", "little")) * multiplier) % (2**130 - 5)
    return ((accumulator + addend) % 2**128).to_bytes(16, "little")


def vectors():
    rng = random.Random(0x8439)
    lengths = [*range(49), 63, 64, 65]
    for length in lengths:
        for key, data in ((bytes(32), bytes(length)), (bytes([255]) * 32, bytes([255]) * length),
                          (rng.randbytes(32), rng.randbytes(length)), (rng.randbytes(32), rng.randbytes(length))):
            yield key, data, tag(key, data)

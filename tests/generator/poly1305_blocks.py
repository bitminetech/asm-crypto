"""Generate Poly1305 accumulator transitions from the RFC 8439 equations."""
import random
import struct

MODULUS = (1 << 130) - 5
ACCUMULATOR_LIMIT = (1 << 130) + (1 << 64)
CLAMP = 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
MASK64 = (1 << 64) - 1


def vectors():
    rng = random.Random(0xB1305)
    counts = (*range(34), 47, 48, 49, 63, 64, 65, 255, 256, 257)
    boundaries = (0, 1, MODULUS - 1, MODULUS, MODULUS + 1, ACCUMULATOR_LIMIT - 1)
    for count in counts:
        for pad in (0, 1):
            maximal = bytes([255]) * count
            for initial in boundaries:
                yield case(initial, CLAMP, rng.getrandbits(128), maximal, pad)
            yield case(rng.randrange(ACCUMULATOR_LIMIT), 0, rng.getrandbits(128), maximal, pad)
            yield case(rng.randrange(ACCUMULATOR_LIMIT), rng.getrandbits(128) & CLAMP,
                       rng.getrandbits(128), rng.randbytes(count), pad)


def case(initial, r, s, data, pad):
    residue = initial
    for offset in range(0, len(data), 16):
        value = int.from_bytes(data[offset:offset + 16], "little") + (pad << 128)
        residue = ((residue + value) * r) % MODULUS
    low, high = r & MASK64, r >> 64
    state = initial.to_bytes(24, "little") + struct.pack("<3Q", low, high, high + high // 4) + s.to_bytes(16, "little")
    return state, data, pad, (residue % MODULUS).to_bytes(24, "little")

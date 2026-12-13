"""Generate valid Poly1305 states and tags from the RFC 8439 equations."""
import random
import struct

MODULUS = (1 << 130) - 5
MASK64 = (1 << 64) - 1
MASK128 = (1 << 128) - 1


def vectors():
    rng = random.Random(1305)
    boundaries = (
        0, 1, MASK64 - 4, MASK64, MASK64 + 1, MASK128,
        MODULUS - 5, MODULUS - 1, MODULUS, MODULUS + 1,
        (1 << 130) - 1, 1 << 130, 2 * MODULUS - 1,
    )
    keys = (0, 1, MASK64, MASK128)
    cases = [(h, s) for h in boundaries for s in keys]
    cases.extend((rng.randrange(2 * MODULUS), rng.getrandbits(128)) for _ in range(128))
    for h, s in cases:
        r = rng.getrandbits(124) & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
        r0, r1 = r & MASK64, r >> 64
        state = struct.pack("<8Q", h & MASK64, (h >> 64) & MASK64, h >> 128,
                            r0, r1, 5 * r1 // 4, s & MASK64, s >> 64)
        tag = ((h % MODULUS + s) & MASK128).to_bytes(16, "little")
        yield state, tag

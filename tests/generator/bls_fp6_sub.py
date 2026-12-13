"""Deterministic Fp6 subtraction inputs and independent modular expectations."""
import random

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB


def cases():
    rng = random.Random(381)
    yield 36, (0,) * 6, (0,) * 6
    yield 36, (P - 1, 2, P - 1, 0, 2, P - 1), (1, P - 1, P - 1, P - 1, 0, 1)
    for bits in (32, 64, 128, 192, 256, 320, 380):
        carry = (1 << bits) - 1
        yield 36, (carry, 1) * 3, (1, carry) * 3
    for _ in range(64):
        a = tuple(rng.randrange(P) for _ in range(6))
        b = tuple(rng.randrange(P) for _ in range(6))
        yield 36, a, b
    # Every permitted overlap of two 8-byte-aligned 288-byte inputs.
    # Restrict each word so either view's top limb is canonical.
    for offset in range(-35, 36):
        words = [rng.getrandbits(60) for _ in range(108)]
        def element(start):
            return tuple(sum(words[start + 6*i + j] << (64*j) for j in range(6)) for i in range(6))
        yield offset, element(36), element(36 + offset)


def vectors():
    for offset, a, b in cases():
        yield offset, a, b, tuple((x - y) % P for x, y in zip(a, b, strict=True))

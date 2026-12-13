"""Pinned RFC 8439 ChaCha20 encryption and generated stream boundary cases."""
import random
import struct

from chacha20_block import block, pinned_rfc, rfc_dump

MAX_BYTES = 257


def xor_stream(key, counter, nonce, source):
    output = bytearray()
    for offset in range(0, len(source), 64):
        stream = block(key, struct.pack("<I", counter + offset // 64), nonce)
        output.extend(a ^ b for a, b in zip(source[offset:offset + 64], stream))
    return bytes(output)


def vectors(cache):
    section = pinned_rfc(cache).split("\n2.4.2.", 1)[1].split("\n2.5.", 1)[0]
    key = bytes(range(32))
    nonce = bytes.fromhex("000000000000004a00000000")
    yield key, struct.pack("<I", 1), nonce, rfc_dump(section, "Plaintext Sunscreen:", 114), rfc_dump(section, "Ciphertext Sunscreen:", 114)

    rng = random.Random(0x84390204)
    boundary_lengths = [0, 1, 7, 8, 9, 31, 63, 64, 65, 127, 128, 129, 191, 192, 193, 256, MAX_BYTES]
    for length in boundary_lengths + [rng.randrange(MAX_BYTES + 1) for _ in range(64)]:
        blocks = (length + 63) // 64
        latest = min((1 << 32) - 1, (1 << 32) - blocks)
        for counter in [0, 1 << 31, latest, rng.randrange(latest + 1)]:
            key, nonce, source = rng.randbytes(32), rng.randbytes(12), rng.randbytes(length)
            yield key, struct.pack("<I", counter), nonce, source, xor_stream(key, counter, nonce, source)

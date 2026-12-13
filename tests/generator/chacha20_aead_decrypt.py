"""Read published decryption vectors and generate independent RFC 8439 boundary cases."""
import random
import struct

from chacha20_block import block
from chacha20_xor import xor_stream
from poly1305_mac import tag

VECTOR_FILES = (
    "chacha20-poly1305-rfc.bin",
    "chacha20-poly1305-generated.bin",
    "chacha20-poly1305-wycheproof.bin",
)


def published(path):
    with path.open("rb") as source:
        def take(size):
            value = source.read(size)
            if len(value) != size:
                raise ValueError(f"{path}: truncated ChaCha20-Poly1305 vector")
            return value

        def word():
            return struct.unpack("<Q", take(8))[0]

        def blob():
            return take(word())

        if take(8) != b"CRYPTOV2":
            raise ValueError(f"{path}: bad vector header")
        for _ in range(word()):
            if word() != 11:
                raise ValueError(f"{path}: wrong vector kind")
            blob()  # Label
            key, nonce = take(32), take(12)
            aad, plaintext, sealed = blob(), blob(), blob()
            status = word()
            if status not in (0, 6) or (status == 0 and len(sealed) != len(plaintext) + 16):
                raise ValueError(f"{path}: bad decryption case")
            yield key, nonce, sealed, aad, plaintext, status
        if source.read(1):
            raise ValueError(f"{path}: trailing bytes")


def pad16(data):
    return data + bytes(-len(data) % 16)


def vectors(directory):
    for name in VECTOR_FILES:
        yield from published(directory / name)
    rng = random.Random(0x84390208)
    for size in (0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257):
        for aad_size in (0, 1, 15, 16, 17, 31, 32, 33, 65):
            key, nonce = rng.randbytes(32), rng.randbytes(12)
            plaintext, aad = rng.randbytes(size), rng.randbytes(aad_size)
            ciphertext = xor_stream(key, 1, nonce, plaintext)
            one_time_key = block(key, bytes(4), nonce)[:32]
            mac = tag(one_time_key, pad16(aad) + pad16(ciphertext) + struct.pack("<QQ", aad_size, size))
            sealed = ciphertext + mac
            yield key, nonce, sealed, aad, plaintext, 0
            changed = sealed[:-1] + bytes([sealed[-1] ^ 1])
            yield key, nonce, changed, aad, b"", 6
    for size in range(16):
        yield rng.randbytes(32), rng.randbytes(12), rng.randbytes(size), b"", b"", 6

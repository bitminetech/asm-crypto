import ctypes as c
import ctypes.util
import hashlib
import random
import struct
import sys
from pathlib import Path


class State(c.Structure):
    _fields_ = [("h", c.c_uint64 * 8), ("low", c.c_uint64), ("high", c.c_uint64),
                ("buffer", c.c_uint64 * 16), ("used", c.c_uint), ("digest_size", c.c_uint)]


lib = c.CDLL(ctypes.util.find_library("crypto"))
transform = lib.SHA512_Transform
transform.argtypes = [c.POINTER(State), c.c_void_p]
transform.restype = None
iv = (0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
      0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179)


def expected(seed, data):
    state = State()
    state.h[:] = seed
    for start in range(0, len(data), 128):
        raw = c.create_string_buffer(data[start:start + 128], 128)
        transform(c.byref(state), c.byref(raw))
    return tuple(state.h)


rng = random.Random(1)
cases = []
for n in (0, 1, 2, 3, 4, 8, 16, 17):
    for byte in (0, 255):
        cases.append(((byte * 0x0101010101010101,) * 8, bytes([byte]) * (128 * n)))
    for _ in range(5):
        cases.append((tuple(rng.getrandbits(64) for _ in range(8)), rng.randbytes(128 * n)))
for n in (0, 1, 111, 112, 128, 256, 1024):
    plain = rng.randbytes(n)
    padded = plain + b"\x80" + bytes((111 - n) % 128) + (8 * n).to_bytes(16, "big")
    assert struct.pack(">8Q", *expected(iv, padded)) == hashlib.sha512(plain).digest()
    cases.append((iv, padded))
with Path(sys.argv[1]).open("wb") as out:
    out.write(struct.pack("<Q", len(cases)))
    for seed, data in cases:
        out.write(struct.pack("<Q8Q", len(data) // 128, *seed))
        out.write(data)
        out.write(struct.pack("<8Q", *expected(seed, data)))

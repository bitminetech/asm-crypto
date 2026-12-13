"""Read the pinned RFC 8439 vectors and generate additional ChaCha20 block cases."""
import hashlib
import random
import re
import struct
import urllib.request

MASK = (1 << 32) - 1
COLUMNS = ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15))
DIAGONALS = ((0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14))


def block(key, counter, nonce):
    initial = struct.unpack("<16I", b"expand 32-byte k" + key + counter + nonce)
    state = list(initial)
    for _ in range(10):
        for a, b, c, d in COLUMNS + DIAGONALS:
            for dst, src, mix, rotate in ((a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)):
                state[dst] = (state[dst] + state[src]) & MASK
                word = state[mix] ^ state[dst]
                state[mix] = ((word << rotate) | (word >> (32 - rotate))) & MASK
    return struct.pack("<16I", *((left + right) & MASK for left, right in zip(initial, state)))


RFC_URL = "https://www.rfc-editor.org/rfc/rfc8439.txt"
RFC_SHA256 = "25bef70fbf7a07ff45c2fe4cb7c6ce954eac687413d8610603268b4e4415324c"


def pinned_rfc(cache):
    path = cache / "sources" / "rfc8439.txt"
    if path.exists():
        data = path.read_bytes()
    else:
        with urllib.request.urlopen(RFC_URL) as reply:
            data = reply.read()
    if hashlib.sha256(data).hexdigest() != RFC_SHA256:
        raise ValueError("RFC 8439 source digest differs from the pin")
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        path.write_bytes(data)
    return data.decode()


def rfc_dump(section, label, size):
    after = section.split(label, 1)[1]
    rows = re.findall(r"^ *[0-9]{3}  ((?:[0-9a-f]{2} ?)+)", after, re.M)
    data = bytes.fromhex(" ".join(rows))[:size]
    if len(data) != size:
        raise ValueError(f"Unexpected RFC 8439 {label} extent")
    return data


def vectors(cache):
    rfc = pinned_rfc(cache)
    section = rfc.split("\n2.3.2.", 1)[1].split("\n2.4.", 1)[0]
    yield bytes(range(32)), struct.pack("<I", 1), bytes.fromhex("000000090000004a00000000"), rfc_dump(section, "Serialized Block:", 64)
    appendix = rfc.split("\nA.1.", 1)[1].split("\nA.2.", 1)[0]
    examples = re.split(r"^  Test Vector #\d+:$", appendix, flags=re.M)[1:]
    if len(examples) != 5:
        raise ValueError("RFC 8439 Appendix A.1 must contain five block vectors")
    for example in examples:
        count = int(re.search(r"Block Counter = (\d+)", example)[1])
        yield rfc_dump(example, "Key:", 32), struct.pack("<I", count), rfc_dump(example, "Nonce:", 12), rfc_dump(example, "Keystream:", 64)

    rng = random.Random(0x8439)
    counts = [0, 1, 2, 0x01020304, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff]
    for value in counts + [rng.getrandbits(32) for _ in range(128)]:
        counter = struct.pack("<I", value)
        for key, nonce in ((bytes(32), bytes(12)), (bytes([255]) * 32, bytes([255]) * 12),
                           (rng.randbytes(32), rng.randbytes(12))):
            yield key, counter, nonce, block(key, counter, nonce)

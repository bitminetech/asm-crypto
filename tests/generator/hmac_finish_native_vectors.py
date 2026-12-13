#!/usr/bin/env python3
"""Generate independent expectations for RFC 2104 steps 5 to 7."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
from struct import pack


def write_vectors(path):
    rng = Random(0x21045C)
    with path.open("wb") as stream:
        for offset in (24, 32, 40, 56, 72, 96):
            for count in range(1025):
                inner = rng.randbytes(count)
                k0 = rng.randbytes(64)
                slack = count % 3 * 8
                outer = bytes(byte ^ 0x5C for byte in k0) + sha256(inner).digest()
                stream.write(pack("<QQQ", offset + count + slack, offset, count))
                stream.write(inner)
                stream.write(k0)
                stream.write(sha256(outer).digest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    write_vectors(parser.parse_args().output)

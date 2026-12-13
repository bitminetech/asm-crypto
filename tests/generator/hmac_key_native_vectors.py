#!/usr/bin/env python3
"""Generate independent RFC 2104 key block expectations for the direct ABI probe."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
from struct import pack


def write_vectors(path):
    rng = Random(0x2104)
    with path.open("wb") as stream:
        for offset in (24, 32, 40, 56, 72, 96):
            for count in range(1025):
                data = rng.randbytes(count)
                slack = (count % 3) * 8
                stream.write(pack("<QQQ", offset + count + slack, offset, count))
                stream.write(data)
                short = sha256(data).digest() if count > 64 else data
                stream.write(short.ljust(64, b"\x00"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    write_vectors(parser.parse_args().output)

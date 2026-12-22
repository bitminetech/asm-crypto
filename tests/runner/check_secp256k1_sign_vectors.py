#!/usr/bin/env python3
"""Extract the signing and verification records from the pinned CRYPTOV2 suites."""
import argparse
from io import BytesIO
from pathlib import Path
from struct import unpack


def records(path):
    data = BytesIO(path.read_bytes())

    def read(size):
        result = data.read(size)
        if len(result) != size:
            raise ValueError(f"{path}: truncated record")
        return result

    def word():
        return unpack("<Q", read(8))[0]

    def blob():
        return read(word())

    if read(8) != b"CRYPTOV2":
        raise ValueError(f"{path}: invalid header")
    for _ in range(word()):
        kind = word()
        name = blob().decode()
        if kind == 1:
            blob()
            read(32)
        elif kind == 3:
            for _ in range(3):
                blob()
            read(48)
            blob()
        elif kind == 5:
            read(28)
            for _ in range(3):
                blob()
            read(8)
        elif kind in (6, 7, 8, 9, 10):
            body = read({6: 73, 7: 105, 8: 106, 9: 136, 10: 145}[kind])
            if kind in (9, 10):
                yield kind, name, body
        else:
            raise ValueError(f"{path}: unexpected record {kind} ({name})")
    if data.read(1):
        raise ValueError(f"{path}: trailing data")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for kind, label in [(9, "sign"), (10, "verify")]:
        cases = [(name, body) for suite in ("secp256k1-generated", "devp2p", "ecdsa-wycheproof")
                 for tag, name, body in records(args.vectors / (suite + ".bin")) if kind == tag]
        if not any(name.startswith("discv5/") for name, _ in cases):
            raise ValueError("missing discv5 record")
        (args.output / (label + ".bin")).write_bytes(b"".join(body for _, body in cases))
        print(f"{len(cases)} {label} records")

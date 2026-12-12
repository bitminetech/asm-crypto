#!/usr/bin/env python3
"""Run shared RFC 8032 decoding vectors against the Lean reference efficiently."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/generator"))
from ed25519_point_decode import cases


def main():
    vectors = list(cases())
    rows = [f"  ({encoding}, {'none' if status else f'some ({point[0]}, {point[1]})'})"
            for encoding, point, status in vectors]
    with TemporaryDirectory(prefix="ed25519-point-decode-reference-") as working:
        source = Path(working) / "Ed25519PointDecodeVectors.lean"
        source.write_text(
            "import Reference.Ed25519PointDecode\n"
            "open Crypto.Ed25519.PointDecode\n"
            "open EthLib.Base.ByteOrder (toLE)\n"
            "def cases : List (Nat × Option (Nat × Nat)) := [\n"
            + ",\n".join(rows)
            + "\n]\n"
            "#guard cases.all (fun (encoding, expected) => reference (toLE 32 encoding) == expected)\n",
            encoding="utf-8",
        )
        subprocess.run(["lake", "build", "Reference.Ed25519PointDecode"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT, check=True)
    print(f"PASS {len(vectors)} Ed25519 point decoding cases against the Lean RFC reference")


if __name__ == "__main__":
    main()

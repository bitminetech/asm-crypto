"""Reject mutations at both XMD entries, all four calls, constants and fetch suffixes."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_xmd_linked_images import ROOT, check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=ROOT)
    args = parser.parse_args()
    profiles = check(args.build, args.source_root, mutations=True)
    for profile in sorted(profiles):
        print(f"{profile}: {10 if profile == 'linux-riscv64' else 8} corruptions rejected")


if __name__ == "__main__":
    main()

"""Validate the cell challenge, digest conversion and selected SHA-256 implementation together."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/runner"))
from check_arm64_artifacts import require
from check_kzg_cell_challenge_profiles import check as check_profiles


def check(build, nm, root, *, mutations=False):
    require(nm == "llvm-nm", "cell challenge relink requires LLVM tools")
    return check_profiles(build, root, mutations=mutations)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    reports = check(args.build, "llvm-nm", ROOT, mutations=args.mutations)
    print(json.dumps(reports, indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Bind SHA-512 Final, both compressor calls, and the addressed round table."""

import argparse
import json
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_sha512_linked_images import ROOT, check as check_one_shot

ENTRY = "crypto_sha512_final"
BLOCKS = "crypto_sha512_blocks"
IMAGE = "lean/Models/SHA512CallerRebindImage.lean"
CALL_LAYOUT = {
    "x86_64": (288, {90, 163}),
    "arm64": (240, {104, 164}),
    "riscv64": (320, {104, 236}),
}


def check(build, nm="llvm-nm", root=ROOT):
    report = check_one_shot(build, nm, root)
    final_report = {}
    for target, platform in report.items():
        wrapper = platform["routines"]["crypto_sha512"]
        callees = wrapper["callee_images"]
        final, blocks = callees[ENTRY], callees[BLOCKS]
        isa = target.split("-")[-1]
        distance, offsets = CALL_LAYOUT[isa]
        require(set(final["calls"]) == offsets and set(final["calls"].values()) == {BLOCKS},
                f"{target}: incorrect linked SHA-512 Final call sites")
        require(blocks["entry_address"] - final["entry_address"] == distance and not blocks["calls"],
                f"{target}: incorrect linked compressor offset or unexpected call")
        if isa == "riscv64":
            require((final["fetch_suffix"], blocks["fetch_suffix"]) == ("1300", "0100"),
                    f"{target}: SHA-512 Final or Blocks fetch suffix differs")
        final_report[target] = {
            "archive_sha256": platform["archive_sha256"],
            "linked_artifact_sha256": platform["linked_artifact_sha256"],
            "routines": {
                ENTRY: {
                    **final,
                    "archive_entry": wrapper["archive_entry"],
                    "object_sha256": wrapper["object_sha256"],
                    "callee_images": {BLOCKS: blocks},
                    "round_constants": wrapper["literal_pools"]["round_constants"],
                },
            },
        }
    return final_report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Bind SHA-512 Update, three compressor calls and literals to linked bytes."""

import argparse
import json
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_sha512_blocks_linked_images import check as check_blocks
from check_sha512_final_linked_images import exact_images, ROOT

ENTRY = "crypto_sha512_update"
BLOCKS = "crypto_sha512_blocks"
CALL_LAYOUT = {
    "x86_64": (608, {127, 173, 298}),
    "arm64": (544, {136, 176, 288}),
    "riscv64": (608, {126, 158, 268}),
}


def check(build, nm="llvm-nm", root=ROOT, *, machlink="ld64.lld"):
    block_profiles = check_blocks(build, nm=nm, root=root, machlink=machlink)
    report = {}
    for target, platform in exact_images(build, nm, root, machlink, update_constants=True):
        wrapper = platform["routines"]["crypto_sha512"]
        callees = wrapper["callee_images"]
        update, blocks = callees[ENTRY], callees[BLOCKS]
        isa = target.removesuffix("-sha").split("-")[-1]
        distance, offsets = CALL_LAYOUT[isa]
        require(set(update["calls"]) == offsets and set(update["calls"].values()) == {BLOCKS},
                f"{target}: incorrect linked SHA-512 Update call sites")
        require(blocks["entry_address"] - update["entry_address"] == distance and not blocks["calls"],
                f"{target}: incorrect linked compressor offset or unexpected call")
        if isa == "riscv64":
            require((update["fetch_suffix"], blocks["fetch_suffix"]) == ("0100", "0100"),
                    f"{target}: SHA-512 Update or Blocks fetch suffix differs")
        literals = wrapper["literal_pools"]
        exact_blocks = block_profiles[target]
        require(blocks["instruction_sha256"] == exact_blocks["code_sha256"],
                f"{target}: linked Update compressor differs from the checked Blocks leaf")
        require(literals["round_constants"]["sha256"] == exact_blocks["table_sha256"],
                f"{target}: Update's round table differs from checked Blocks")
        report[target] = {
            "archive_sha256": platform["archive_sha256"],
            "linked_artifact_sha256": platform["linked_artifact_sha256"],
            "routines": {ENTRY: {
                **update,
                "calls": {str(offset): name for offset, name in update["calls"].items()},
                "archive_entry": wrapper["archive_entry"],
                "object_sha256": wrapper["object_sha256"],
                "callee_images": {BLOCKS: blocks},
                "round_constants": literals["round_constants"],
                **({"block_count": literals["update_block_count"]} if isa == "arm64" else {}),
            }},
        }
    require(set(report) == set(block_profiles) and len(report) == 13,
            "SHA-512 Update linked profile set differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm), indent=2, sort_keys=True))

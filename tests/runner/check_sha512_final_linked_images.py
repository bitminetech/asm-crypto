#!/usr/bin/env python3
"""Bind SHA-512 Final, both compressor calls, and the addressed round table."""

import argparse
import json
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_sha512_linked_images import MACHINES, ROOT, check_target
from check_sha512_blocks_linked_images import check as check_blocks

ENTRY = "crypto_sha512_final"
BLOCKS = "crypto_sha512_blocks"
IMAGE = "lean/Models/SHA512CallerRebindImage.lean"
CALL_LAYOUT = {
    "x86_64": (288, {90, 163}),
    "arm64": (240, {104, 164}),
    "riscv64": (320, {104, 236}),
}


def exact_images(build, nm, root, machlink, *, update_constants=False):
    with TemporaryDirectory() as scratch:
        for isa in MACHINES:
            operating_systems = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name in operating_systems:
                for variant in variants:
                    target = f"{os_name}-{isa}{variant}"
                    directory = build / f"{os_name}-{isa}"
                    archive = directory / f"libasm-crypto{variant}.a"
                    binary = directory / (f"runner{variant}.exe" if os_name == "windows"
                                          else f"runner{variant}")
                    if os_name == "macos" and not binary.is_file():
                        binary = Path(scratch) / target
                        subprocess.run(
                            [machlink, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                             "-no_uuid", "-e", "_crypto_sha512", "-u", "_crypto_sha512",
                             "-o", binary, archive], check=True, capture_output=True,
                        )
                    yield target, check_target(binary, archive, isa, os_name, nm, root,
                                               member_bytes=(directory / "sha512.o").read_bytes(),
                                               final_constants=True, update_constants=update_constants)


def check(build, nm="llvm-nm", root=ROOT, *, machlink="ld64.lld"):
    block_profiles = check_blocks(build, nm=nm, root=root, machlink=machlink)
    final_report = {}
    for target, platform in exact_images(build, nm, root, machlink):
        wrapper = platform["routines"]["crypto_sha512"]
        callees = wrapper["callee_images"]
        final, blocks = callees[ENTRY], callees[BLOCKS]
        isa = target.removesuffix("-sha").split("-")[-1]
        distance, offsets = CALL_LAYOUT[isa]
        require(set(final["calls"]) == offsets and set(final["calls"].values()) == {BLOCKS},
                f"{target}: incorrect linked SHA-512 Final call sites")
        require(blocks["entry_address"] - final["entry_address"] == distance and not blocks["calls"],
                f"{target}: incorrect linked compressor offset or unexpected call")
        if isa == "riscv64":
            require((final["fetch_suffix"], blocks["fetch_suffix"]) == ("1300", "0100"),
                    f"{target}: SHA-512 Final or Blocks fetch suffix differs")
        exact_blocks = block_profiles[target]
        require(blocks["instruction_sha256"] == exact_blocks["code_sha256"],
                f"{target}: linked Final compressor differs from the checked Blocks leaf")
        literal_pools = wrapper["literal_pools"]
        require(literal_pools["round_constants"]["sha256"] == exact_blocks["table_sha256"],
                f"{target}: Final's linked round table differs from checked Blocks")
        final_report[target] = {
            "archive_sha256": platform["archive_sha256"],
            "linked_artifact_sha256": platform["linked_artifact_sha256"],
            "routines": {
                ENTRY: {
                    **final,
                    "calls": {str(offset): name for offset, name in final["calls"].items()},
                    "archive_entry": wrapper["archive_entry"],
                    "object_sha256": wrapper["object_sha256"],
                    "callee_images": {BLOCKS: blocks},
                    "round_constants": literal_pools["round_constants"],
                    **({"block_count": literal_pools["final_block_count"]} if isa == "arm64" else {}),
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

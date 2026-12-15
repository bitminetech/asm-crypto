#!/usr/bin/env python3
"""Reject altered cache bounds, hit tests and writes, call targets and Sail fetch suffix."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_key_cache_fill_linked_images as key
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    key.require(actual == expected, f"{path}: key cache fill wrapper image differs")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="bls-key-cache-fill-mutations-") as scratch:
        for isa, fast, branch, hit, reject, call_delta in (
            ("arm64", False, 56, 200, 220, 0),
            ("arm64", True, 56, 200, 220, 0),
            ("x86_64", False, 37, 159, 275, 1),
            ("x86_64", True, 37, 159, 275, 1),
            ("riscv64", False, 47, 131, 171, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
            offset = key.public_entry(runner, "linux", "llvm-nm", key.SIZES[isa], key.LEAF)
            changes = [("overflow branch", branch, "wrapper image differs"),
                       ("cache hit", hit, "wrapper image differs"),
                       ("invalid key", reject, "wrapper image differs")]
            changes.extend((name, site + call_delta, "unexpected BLS key cache fill call targets")
                           for name, site in zip(key.CHILDREN, model[1], strict=True))
            if isa == "riscv64":
                changes.append(("Sail fetch suffix", key.SIZES[isa], "wrapper image differs"))
            for name, index, reason in changes:
                changed = Path(scratch) / f"{profile}-{index}"
                mutate_instruction(runner, changed, offset + index)
                rejects(lambda: require_image(changed, isa, model), reason)
                print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

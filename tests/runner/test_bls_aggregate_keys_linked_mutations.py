#!/usr/bin/env python3
"""Reject altered aggregation gates, Montgomery one, call targets and Sail fetch suffix."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_aggregate_keys_linked_images as key
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    key.require(actual == expected, f"{path}: public key aggregation wrapper image differs")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="bls-aggregate-keys-mutations-") as scratch:
        for isa, fast, empty, predicate, call_delta in (
            ("arm64", False, 44, 152, 0),
            ("arm64", True, 44, 152, 0),
            ("x86_64", False, 35, 227, 1),
            ("x86_64", True, 35, 227, 1),
            ("riscv64", False, 41, 143, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
            offset = key.region("linux", runner, isa, key.LEAF, key.SIZES[isa], "llvm-nm")[0]
            changes = [("empty branch", empty, "wrapper image differs"),
                       ("validation branch", predicate, "wrapper image differs"),
                       ("Montgomery one", model[2][2], "field one differs")]
            changes.extend((name, site + call_delta, "unexpected BLS public key aggregation call targets")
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

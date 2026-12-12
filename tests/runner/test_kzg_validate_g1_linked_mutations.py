#!/usr/bin/env python3
"""Reject mutated infinity paths, constants, point calls and Sail fetch bytes."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_validate_g1_linked_images as key
from check_kzg_fr_inverse_linked_images import find_local
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    key.require(actual == expected, f"{path}: KZG G1 validation wrapper image differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="kzg-validate-g1-mutations-") as scratch:
        for isa, fast, predicate, call_delta in (
            ("arm64", False, 112, 0),
            ("arm64", True, 112, 0),
            ("x86_64", False, 23, 2),
            ("x86_64", True, 23, 2),
            ("riscv64", False, 36, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
            offset = find_local(runner, key.LEAF, "llvm-nm", key.SIZES[isa])
            changes = [
                ("infinity dispatch", predicate, "wrapper image differs"),
                ("Montgomery one", model[4], "incorrect Montgomery one literal"),
            ]
            changes.extend((name, site + call_delta, "unexpected KZG G1 validation call targets")
                           for name, site in zip(("point call",), model[1]))
            if isa == "riscv64":
                changes.append(("Sail fetch suffix", key.SIZES[isa], "wrapper image differs"))
            for name, index, reason in changes:
                changed = Path(scratch) / f"{profile}-{index}"
                mutate_instruction(runner, changed, offset + index)
                rejects(lambda: require_image(changed, isa, model), reason)
                print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

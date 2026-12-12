#!/usr/bin/env python3
"""Check that linked validation result, point call and Sail fetch bytes are bound."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_key_validate_linked_images as key
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    key.require(actual == expected, f"{path}: key validation wrapper image differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="bls-key-validate-mutations-") as scratch:
        for isa, fast, predicate, call_delta in (
            ("arm64", False, 48, 0),
            ("arm64", True, 48, 0),
            ("x86_64", False, 34, 1),
            ("x86_64", True, 34, 1),
            ("riscv64", False, 40, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
            offset = key.public_entry(runner, "linux", "llvm-nm", key.SIZES[isa])
            changes = [("Boolean result", predicate, "wrapper image differs")]
            changes.extend((name, site + call_delta, "unexpected BLS key validation call targets")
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

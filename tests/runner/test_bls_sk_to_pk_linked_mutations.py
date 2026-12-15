#!/usr/bin/env python3
"""Check that linked generator, field one, validation branch, child calls and Sail fetch bytes are bound."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_sk_to_pk_linked_images as key
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, parser):
    actual = key.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", parser)
    key.require(actual == expected, f"{path}: public key derivation wrapper image differs")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=key.ROOT / "build")
    args = cli.parse_args()
    parsers = key.secret.linux_images(args.build, "llvm-nm", "llvm-objdump")
    with TemporaryDirectory(prefix="bls-sk-to-pk-mutations-") as scratch:
        for isa, fast, predicate, call_delta in (
            ("arm64", False, 52, 0),
            ("arm64", True, 52, 0),
            ("x86_64", False, 39, 1),
            ("x86_64", True, 39, 1),
            ("riscv64", False, 40, 2),
        ):
            profile = isa + ("-sha" if fast else "")
            runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
            parser = parsers[isa]
            model = key.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", parser)
            offset = key.public_entry(runner, "linux", "llvm-nm", key.SIZES[isa])
            changes = [("validation branch", predicate, "wrapper image differs"),
                       ("generator x", model[2][3], "generator coordinates differ"),
                       ("generator y", model[2][3] + 48, "generator coordinates differ"),
                       ("Montgomery one", model[2][4], "field one differs")]
            changes.extend((name, site + call_delta, "unexpected BLS public key derivation call targets")
                           for name, site in zip(key.CHILDREN, model[1], strict=True))
            if isa == "riscv64":
                changes.append(("Sail fetch suffix", key.SIZES[isa], "wrapper image differs"))
            for name, index, reason in changes:
                changed = Path(scratch) / f"{profile}-{index}"
                mutate_instruction(runner, changed, offset + index)
                rejects(lambda: require_image(changed, isa, model, parser), reason)
                print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

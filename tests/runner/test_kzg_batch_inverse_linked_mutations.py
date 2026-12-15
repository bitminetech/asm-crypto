#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_batch_inverse_linked_images as batch
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected):
    actual = batch.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump")
    batch.require(actual == expected, f"{path}: batch inverse wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (81, 97, 145, 253, 297, 0),
    "x86_64": (72, 100, 140, 263, 310, 1),
    "riscv64": (76, 92, 142, 228, 262, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=batch.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    with TemporaryDirectory(prefix="kzg-batch-inverse-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                model = batch.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump")
                entry = batch.find_local(runner, batch.LEAF, "llvm-nm", batch.SIZES[isa])
                labels = ("loop limit", "prefix store", "forward zero", "backward zero", "result store")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG batch inverse call targets")
                               for name, site in zip(batch.CHILDREN, model[1], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", batch.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

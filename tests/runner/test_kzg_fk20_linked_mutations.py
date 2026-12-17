#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_fk20_linked_images as fk20
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = fk20.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    fk20.require(actual == expected, f"{path}: FK20 wrapper image differs")


# Alter loop termination and padding without changing instruction widths.
OFFSETS = {
    "arm64": (161, 165, 169, 273, 277, 365, 369, 0),
    "x86_64": (167, 169, 172, 359, 365, 484, 489, 1),
    "riscv64": (149, 153, 157, 261, 265, 371, 375, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=fk20.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-fk20-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else fk20.check(
        args.build, "llvm-nm", fk20.ROOT)
    with TemporaryDirectory(prefix="kzg-fk20-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                fk20.require(fk20.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = fk20.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = fk20.find_local(runner, fk20.LEAF, "llvm-nm", fk20.SIZES[isa])
                labels = ("shift limit", "shift branch", "padding start", "padding limit",
                          "padding branch", "proof limit", "proof branch")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG FK20 call targets")
                               for name, site in zip(fk20.CHILDREN, model[1], strict=True))
                for offset, label in zip(model[2][-4:],
                                         ("Montgomery one", "root order", "point count", "point stride"),
                                         strict=True):
                    if label == "Montgomery one" and isa != "x86_64":
                        offset += 56
                    changes.append((label, offset, f"wrong FK20 {label}"))
                changes.extend((child, off, f"called {child} differs from its verified image")
                               for child, off in zip(fk20.CHILDREN, model[2][:-4], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", fk20.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

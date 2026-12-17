#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_g1_lincomb_linked_images as lincomb
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = lincomb.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    lincomb.require(actual == expected, f"{path}: lincomb wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (45, 53, 73, 109, 137, 161, 165, 213, 233, 245, 253, 265, 0),
    "x86_64": (33, 42, 59, 103, 142, 170, 175, 234, 256, 271, 289, 304, 1),
    "riscv64": (42, 52, 64, 106, 130, 154, 158, 208, 224, 234, 246, 260, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=lincomb.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-g1-lincomb-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else lincomb.check(
        args.build, "llvm-nm", lincomb.ROOT)
    with TemporaryDirectory(prefix="kzg-g1-lincomb-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                lincomb.require(lincomb.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = lincomb.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = lincomb.find_local(runner, lincomb.LEAF, "llvm-nm", lincomb.SIZES[isa])
                labels = ("scalar stride", "workspace bound", "capacity branch", "zero count",
                          "conversion loop", "digit load", "scan branch", "clear store",
                          "bucket bound", "bucket shift", "bucket branch", "point stride")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG G1 linear combination call targets")
                               for name, site in zip((lincomb.CHILDREN[i] for i in lincomb.ORDER), model[1], strict=True))
                changes.append(("infinity", model[2][-1], "wrong Jacobian infinity"))
                for child, off, name in zip(lincomb.CHILDREN, model[2][:-1], ("Fr conversion", "addition"), strict=True):
                    changes.append((child, off, f"called {name} differs from its verified image"))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", lincomb.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

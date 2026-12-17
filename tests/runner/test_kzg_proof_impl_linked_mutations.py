#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_proof_impl_linked_images as implementation
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = implementation.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    implementation.require(actual == expected, f"{path}: proof implementation wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (70, 98, 138, 141, 165, 217, 242, 253, 286, 289, 306, 0),
    "x86_64": (52, 83, 148, 153, 202, 241, 281, 289, 341, 347, 365, 1),
    "riscv64": (56, 74, 119, 122, 160, 192, 222, 231, 269, 272, 287, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=implementation.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-proof-impl-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else implementation.check(
        args.build, "llvm-nm", implementation.ROOT)
    with TemporaryDirectory(prefix="kzg-proof-impl-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                implementation.require(implementation.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = implementation.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = implementation.find_local(runner, implementation.LEAF, "llvm-nm", implementation.SIZES[isa])
                labels = ("evaluation capacity", "shift stride", "subtraction limit", "subtraction branch",
                          "denominator offset", "domain branch", "quotient capacity", "quotient jump",
                          "quotient limit", "quotient branch", "combination count")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG proof implementation call targets")
                               for name, site in zip((implementation.CHILDREN[i] for i in implementation.ORDER), model[1], strict=True))
                changes.append(("inverse count", model[2][-1], "wrong inversion count"))
                changes.extend((child, off, f"called {child} differs from its verified image")
                               for child, off in zip(implementation.CHILDREN, model[2][:-1], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", implementation.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reject altered bounds, branches, stores, call sites and RISC-V fetch bytes."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_quotient_in_domain_linked_images as quotient
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def require_image(path, isa, expected, children):
    actual = quotient.inspect(path, "linux", isa, "llvm-nm", "llvm-objdump", children)
    quotient.require(actual == expected, f"{path}: quotient wrapper image differs")


# Byte positions preserve instruction lengths so these negative controls also
# exercise the decoded branch destinations and the individual child bindings.
OFFSETS = {
    "arm64": (109, 113, 245, 249, 237, 0),
    "x86_64": (121, 125, 325, 330, 306, 1),
    "riscv64": (93, 97, 213, 217, 208, 2),
}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build", type=Path, default=quotient.ROOT / "build")
    cli.add_argument("--isa", choices=OFFSETS)
    args = cli.parse_args()
    artifacts = args.build / "verification" / "kzg-quotient-in-domain-artifacts.json"
    rows = json.loads(artifacts.read_text()) if artifacts.is_file() else quotient.check(
        args.build, "llvm-nm", quotient.ROOT)
    with TemporaryDirectory(prefix="kzg-quotient-in-domain-mutations-") as scratch:
        for isa, offsets in OFFSETS.items():
            if args.isa and args.isa != isa:
                continue
            for fast in ([False] if isa == "riscv64" else [False, True]):
                profile = isa + ("-sha" if fast else "")
                runner = args.build / f"linux-{isa}" / ("runner-sha" if fast else "runner")
                receipt = rows["linux-" + profile]
                children = receipt["children"]
                quotient.require(quotient.BINDER.sha256(runner.read_bytes()) == receipt["runner_sha256"],
                                 "mutation test requires the checked runner")
                model = quotient.inspect(runner, "linux", isa, "llvm-nm", "llvm-objdump", children)
                entry = quotient.find_local(runner, quotient.LEAF, "llvm-nm", quotient.SIZES[isa])
                labels = ("factor limit", "factor branch", "sum limit", "sum branch", "result store")
                changes = [(name, pos, "wrapper image differs")
                           for name, pos in zip(labels, offsets[:-1], strict=True)]
                changes.extend((f"{name} at {site}", site + offsets[-1], "unexpected KZG quotient call targets")
                               for name, site in zip((quotient.CHILDREN[i] for i in quotient.ORDER), model[1], strict=True))
                changes.append(("inverse count", model[2][-1], "wrong inversion count"))
                changes.extend((child, off, f"called {child} differs from its verified image")
                               for child, off in zip(quotient.CHILDREN, model[2][:-1], strict=True))
                if isa == "riscv64":
                    changes.append(("Sail fetch suffix", quotient.SIZES[isa], "wrapper image differs"))
                changed = Path(scratch) / profile
                for name, index, reason in changes:
                    mutate_instruction(runner, changed, entry + index)
                    rejects(lambda: require_image(changed, isa, model, children), reason)
                    print(f"PASS rejected {profile} {name} mutation")


if __name__ == "__main__":
    main()

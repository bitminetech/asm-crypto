#!/usr/bin/env python3
"""Reject changes to each callee, each call, argument literals and return fetch."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_blob_to_kzg_commitment_linked_images as commitment
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def check_runner(runner, profile, isa, receipt, changed):
    nm = "llvm-nm"
    native = commitment.native
    commitment.require(native.digest(runner.read_bytes()) == receipt["runner_sha256"],
                  "mutation test requires the checked runner")
    _, size, sites = commitment.LAYOUT[isa]
    entry = commitment.public_entry(runner, "linux", nm, size, commitment.SYMBOL)
    children = (receipt["callee_blob"], receipt["callee_lincomb"], receipt["callee_compress"])

    def image(path):
        return commitment.linked(path, "linux", isa, nm, "llvm-objdump", children)

    _, result = image(runner)
    changes = []
    for index, (site, target) in enumerate(zip(sites, commitment.CALLEES, strict=True)):
        shift = {"arm64": 0, "riscv64": 2, "x86_64": 1}[isa]
        failure = f"wrong linked {target} call"
        changes.append((f"{target} at {site}", site + shift, failure))
        changes.append((target, result[1 + index], failure))
    changes.append(("field count", result[-2][0], "incorrect blob-to-kzg-commitment argument buffer"))
    if isa == "riscv64":
        changes.append(("Sail fetch suffix", size, "return fetch suffix differs"))
    for name, index, reason in changes:
        mutate_instruction(runner, changed, entry + index)
        rejects(lambda: image(changed), reason)
        print(f"PASS rejected {profile} {name} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=commitment.ROOT / "build")
    parser.add_argument("--isa", choices=commitment.LAYOUT)
    args = parser.parse_args()
    path = args.build / "verification" / "kzg-blob-to-kzg-commitment-artifacts.json"
    records = json.loads(path.read_text()) if path.is_file() else commitment.check(args.build, "llvm-nm", commitment.ROOT)
    with TemporaryDirectory(prefix="kzg-blob-to-kzg-commitment-mutations-") as scratch:
        for isa in commitment.LAYOUT:
            if args.isa and args.isa != isa:
                continue
            for variant in ([""] if isa == "riscv64" else ["", "-sha"]):
                runner = args.build / f"linux-{isa}" / f"runner{variant}"
                profile = isa + variant
                check_runner(runner, profile, isa, records["linux-" + profile], Path(scratch) / profile)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reject changes to each callee, each call, argument literals and return fetch."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_compute_blob_kzg_proof_linked_images as opening
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def check_runner(runner, profile, isa, receipt, changed):
    nm = "llvm-nm"
    native = opening.native
    opening.require(native.digest(runner.read_bytes()) == receipt["runner_sha256"],
                  "mutation test requires the checked runner")
    _, size, sites = opening.LAYOUT[isa]
    entry = opening.public_entry(runner, "linux", nm, size, opening.SYMBOL)
    children = (receipt["callee_validate"], receipt["callee_blob"], receipt["callee_hash"],
                receipt["callee_opening"], receipt["callee_compress"])

    def image(path):
        return opening.linked(path, "linux", isa, nm, "llvm-objdump", children, "runner")

    _, result = image(runner)
    changes = []
    for index, (site, target) in enumerate(zip(sites, opening.CALLEES, strict=True)):
        shift = {"arm64": 0, "riscv64": 2, "x86_64": 1}[isa]
        failure = f"wrong linked {target} call"
        changes.append((f"{target} at {site}", site + shift, failure))
        changes.append((target, result[1 + index], failure))
    changes.append(("field count", result[-2][0], "incorrect compute-blob-kzg-proof argument buffer"))
    if isa == "arm64":
        changes.append(("challenge capacity", 124, "incorrect challenge capacity"))
    if isa == "riscv64":
        changes.append(("Sail fetch suffix", size, "return fetch suffix differs"))
    for name, index, reason in changes:
        mutate_instruction(runner, changed, entry + index)
        rejects(lambda: image(changed), reason)
        print(f"PASS rejected {profile} {name} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=opening.ROOT / "build")
    parser.add_argument("--isa", choices=opening.LAYOUT)
    args = parser.parse_args()
    path = args.build / "verification" / "kzg-compute-blob-kzg-proof-artifacts.json"
    records = json.loads(path.read_text()) if path.is_file() else opening.check(args.build, "llvm-nm", opening.ROOT)
    with TemporaryDirectory(prefix="kzg-compute-blob-kzg-proof-mutations-") as scratch:
        for isa in opening.LAYOUT:
            if args.isa and args.isa != isa:
                continue
            for variant in ([""] if isa == "riscv64" else ["", "-sha"]):
                runner = args.build / f"linux-{isa}" / f"runner{variant}"
                profile = isa + variant
                check_runner(runner, profile, isa, records["linux-" + profile], Path(scratch) / profile)


if __name__ == "__main__":
    main()

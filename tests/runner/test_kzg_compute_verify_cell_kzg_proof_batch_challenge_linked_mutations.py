#!/usr/bin/env python3
"""Reject changes to each callee, each call, argument literals and return fetch."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_images as coeff
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def check_runner(runner, profile, isa, receipt, changed):
    nm = "llvm-nm"
    native = coeff.native
    coeff.require(native.digest(runner.read_bytes()) == receipt["runner_sha256"],
                  "mutation test requires the checked runner")
    _, size, sites = coeff.LAYOUT[isa]
    entry = coeff.public_entry(runner, "linux", nm, size, coeff.SYMBOL)
    children = (receipt["callee_blob"], receipt["callee_validate"],
                receipt["callee_hash"], receipt["callee_encode"], receipt["callee_indices"])

    def image(path):
        return coeff.linked(path, "linux", isa, nm, "llvm-objdump", children, "runner")

    _, result = image(runner)
    changes = []
    for index, (site, target) in enumerate(zip(sites, coeff.CALLEES, strict=True)):
        shift = {"arm64": 0, "riscv64": 2, "x86_64": 1}[isa]
        failure = f"wrong linked {target} call"
        changes.append((f"{target} at {site}", site + shift, failure))
        if target not in coeff.CALLEES[:index]:
            changes.append((target, result[1 + index], failure))
    changes.append(("field count", result[-2][0], "incorrect cell batch challenge argument buffer"))
    if isa == "riscv64":
        changes.append(("Sail fetch suffix", size, "return fetch suffix differs"))
    for name, index, reason in changes:
        mutate_instruction(runner, changed, entry + index)
        rejects(lambda: image(changed), reason)
        print(f"PASS rejected {profile} {name} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=coeff.ROOT / "build")
    parser.add_argument("--isa", choices=coeff.LAYOUT)
    args = parser.parse_args()
    path = args.build / "verification" / "kzg-compute-verify-cell-kzg-proof-batch-challenge-artifacts.json"
    records = json.loads(path.read_text()) if path.is_file() else coeff.check(args.build, "llvm-nm", coeff.ROOT)
    with TemporaryDirectory(prefix="kzg-compute-verify-cell-kzg-proof-batch-challenge-mutations-") as scratch:
        for isa in coeff.LAYOUT:
            if args.isa and args.isa != isa:
                continue
            for variant in ([""] if isa == "riscv64" else ["", "-sha"]):
                runner = args.build / f"linux-{isa}" / f"runner{variant}"
                profile = isa + variant
                check_runner(runner, profile, isa, records["linux-" + profile], Path(scratch) / profile)


if __name__ == "__main__":
    main()

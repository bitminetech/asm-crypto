#!/usr/bin/env python3
"""Reject changes to each callee, each call, argument literals and return fetch."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_coset_fft_linked_images as coset
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def check_runner(runner, profile, isa, receipt, changed):
    nm = "llvm-nm"
    native = coset.native
    coset.require(native.digest(runner.read_bytes()) == receipt["runner_sha256"],
                  "mutation test requires the checked runner")
    _, size, sites = coset.LAYOUT[isa]
    entry = native.find_local(runner, coset.SYMBOL, nm, size)
    args = [receipt["callee_shift"], receipt["callee_fft"]]

    def image(path):
        return coset.linked(path, "linux", isa, nm, "llvm-objdump", *args)

    _, result = image(runner)
    changes = []
    for site, target in zip(sites, coset.CALLEES, strict=True):
        shift = {"arm64": 0, "riscv64": 2, "x86_64": 1}[isa]
        changes.append((f"{target} at {site}", site + shift, f"call at {site} does not reach checked"))
    for idx, target in enumerate(dict.fromkeys(coset.CALLEES)):
        changes.append((target, result[1 + idx], "has different instructions"))
    for idx, name in enumerate(("forward factor", "inverse factor")):
        changes.append((name, result[-2][idx], "incorrect coset-fft argument buffer"))
    if isa == "riscv64":
        changes.append(("Sail fetch suffix", size, "return fetch suffix differs"))
    for name, index, reason in changes:
        mutate_instruction(runner, changed, entry + index)
        rejects(lambda: image(changed), reason)
        print(f"PASS rejected {profile} {name} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=coset.ROOT / "build")
    parser.add_argument("--isa", choices=coset.LAYOUT)
    args = parser.parse_args()
    path = args.build / "verification" / "kzg-coset-fft-artifacts.json"
    records = json.loads(path.read_text()) if path.is_file() else coset.check(args.build, "llvm-nm", coset.ROOT)
    with TemporaryDirectory(prefix="kzg-coset-fft-mutations-") as scratch:
        for isa in coset.LAYOUT:
            if args.isa and args.isa != isa:
                continue
            for variant in ([""] if isa == "riscv64" else ["", "-sha"]):
                runner = args.build / f"linux-{isa}" / f"runner{variant}"
                profile = isa + variant
                check_runner(runner, profile, isa, records["linux-" + profile], Path(scratch) / profile)


if __name__ == "__main__":
    main()

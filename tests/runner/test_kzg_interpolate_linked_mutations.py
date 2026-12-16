#!/usr/bin/env python3
"""Reject changes to each callee, each call, argument literals and return fetch."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_interpolate_linked_images as interpolation
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import rejects


def check_runner(runner, profile, isa, receipt, changed):
    nm = "llvm-nm"
    native = interpolation.native
    interpolation.require(native.digest(runner.read_bytes()) == receipt["runner_sha256"],
                  "mutation test requires the checked runner")
    _, size, sites = interpolation.LAYOUT[isa]
    entry = native.find_local(runner, interpolation.SYMBOL, nm, size)
    args = []
    for site, target in zip(sites[:2], interpolation.CALLEES[:2], strict=True):
        pc = native.find_local(runner, target, nm)
        length = (interpolation.roots.LAYOUT[isa][1] if site == sites[0] else interpolation.bit_reversal.LAYOUT[isa][2])
        args.append([native.code_at(runner, "linux", isa, pc, length, target)])
    args.extend(receipt["callee_" + name] for name in ("fft", "inverse", "shift"))

    def image(path):
        return interpolation.linked(path, "linux", isa, nm, "llvm-objdump", *args)

    _, result = image(runner)
    changes = []
    for index, (site, target) in enumerate(zip(sites, interpolation.CALLEES, strict=True)):
        shift = {"arm64": 0, "riscv64": 2, "x86_64": 1}[isa]
        call = "call does not reach checked" if index < 2 else f"interpolation callee {target} differs"
        body = "has different instructions" if index < 2 else f"interpolation callee {target} differs"
        changes.append((f"{target} at {site}", site + shift, call))
        changes.append((target, result[1 + index], body))
    for idx, name in ((0, "root order"), (1, "array length"), (2, "stride"), (4, "inverse flag")):
        changes.append((name, result[-2][idx], "incorrect interpolation argument buffer"))
    if isa == "riscv64":
        changes.append(("Sail fetch suffix", size, "return fetch suffix differs"))
    for name, index, reason in changes:
        mutate_instruction(runner, changed, entry + index)
        rejects(lambda: image(changed), reason)
        print(f"PASS rejected {profile} {name} mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=interpolation.ROOT / "build")
    parser.add_argument("--isa", choices=interpolation.LAYOUT)
    args = parser.parse_args()
    path = args.build / "verification" / "kzg-interpolate-artifacts.json"
    records = json.loads(path.read_text()) if path.is_file() else interpolation.check(args.build, "llvm-nm", interpolation.ROOT)
    with TemporaryDirectory(prefix="kzg-interpolate-mutations-") as scratch:
        for isa in interpolation.LAYOUT:
            if args.isa and args.isa != isa:
                continue
            for variant in ([""] if isa == "riscv64" else ["", "-sha"]):
                runner = args.build / f"linux-{isa}" / f"runner{variant}"
                profile = isa + variant
                check_runner(runner, profile, isa, records["linux-" + profile], Path(scratch) / profile)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Reject changes to the linked G2 affine wrapper, its calls and its RV64 fetch suffix."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_affine_linked_images as linked
from test_bls_fp2_mul_fp_standard_linked_images import position


def check(build, root):
    nm, objdump = "llvm-nm", "llvm-objdump"
    targets = linked.check(build, nm, root)
    with TemporaryDirectory(prefix="g2-affine-mutations-") as directory:
        mutations = [
            ("x86_64", True, "wrong-affine-call", "unexpected G2 affine call targets",
             lambda report, size: report["call_sites"][0] + 1),
            ("arm64", False, "wrong-affine-copy", "G2 affine code differs",
             lambda report, size: report["call_sites"][3] + 4),
            ("riscv64", False, "wrong-return-fetch-suffix", "G2 affine return fetch suffix differs",
             lambda report, size: size),
        ]
        for isa, fast, name, expected, offset in mutations:
            target = f"linux-{isa}"
            report = targets[target + ("-sha" if fast else "")]
            runner = build / target / ("runner-sha" if fast else "runner")
            size = linked.SIZES[isa]
            entry, _ = linked.region("linux", runner, isa, linked.ENTRY, size, nm)
            data = bytearray(runner.read_bytes())
            data[position(data, entry + offset(report, size))] ^= 1
            mutated = Path(directory) / name
            mutated.write_bytes(data)
            children = {child: report[child.LEAF] for child, _ in linked.CHILDREN}
            try:
                code, _, _, suffix = linked.inspect(mutated, "linux", isa, children, nm, objdump)
                linked.require(linked.BINDER.sha256(b"".join(code)) == report["code_sha256"],
                               "G2 affine code differs")
                linked.require(suffix.hex() == report["return_fetch_suffix"],
                               "G2 affine return fetch suffix differs")
            except ValueError as error:
                if expected not in str(error):
                    raise
            else:
                raise ValueError(f"{name} mutation accepted")
            print(f"PASS rejected {name} mutation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=linked.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=linked.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

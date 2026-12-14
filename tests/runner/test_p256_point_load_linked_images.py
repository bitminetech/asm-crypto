#!/usr/bin/env python3
"""Reject isolated mutations in the P-256 point loader, linked children and callers."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_p256_point_load_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def expect_rejected(path, address, destination, inspect, reason):
    data = bytearray(path.read_bytes())
    data[position(data, address)] ^= 1
    destination.write_bytes(data)
    try:
        inspect(destination)
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise ValueError(f"{destination.name}: mutation was accepted")
    print(f"PASS rejected {destination.name} mutation")


def check(build, directory, root):
    def profile(isa, suffix=""):
        path = build / f"linux-{isa}" / ("runner" + suffix)
        namespace, _ = image.TARGETS[isa]
        expected = {symbol: image.source_bytes((root / f"lean/Models/{model}.lean").read_text(), namespace)
                    for symbol, model in image.MODELS.items()}

        def inspect(binary):
            return image.inspect(binary, "linux", isa, "llvm-nm", expected, image.constants(root))

        return path, inspect, inspect(path), len(expected[image.ENTRY])

    x86, inspect, record, _ = profile("x86_64", "-sha")
    rv, check_rv, riscv, size = profile("riscv64")
    arm, check_arm, arm64, _ = profile("arm64")
    expect_rejected(x86, record["entry"] + image.SITES["x86_64"][0] + 1,
                    directory / "wrong-multiply-call", inspect, "differs from the Lean image")
    expect_rejected(rv, riscv["entry"] + size, directory / "wrong-return-fetch-suffix",
                    check_rv, "fetch suffix differs")
    expect_rejected(arm, arm64["entry"] + arm64["constants"][1],
                    directory / "wrong-coefficient", check_arm, "P-256 constants differ")
    import subprocess
    symbols = subprocess.check_output(["llvm-nm", "-n", x86], text=True)
    entry, = [int(row.split()[0], 16) for row in symbols.splitlines() if row.endswith(" T crypto_p256_ecdh")]
    expect_rejected(x86, entry + image.CALLERS["x86_64"][0][0] - 1,
                    directory / "wrong-ecdh-output", inspect, "argument setup differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="p256-point-load-mutations-") as temp:
        check(args.build, Path(temp), args.source_root)

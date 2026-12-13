#!/usr/bin/env python3
"""Check that isolated G1 affine wrapper and transitive constant mutations fail."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_affine_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def check(build, root):
    nm, objdump = "llvm-nm", "llvm-objdump"
    targets = image.check(build, nm, root)
    with TemporaryDirectory(prefix="g1-affine-mutations-") as directory:
        for profile, isa, model in (("linux-x86_64-sha", "x86_64", "x86_64-sha"),
                                     ("linux-arm64", "arm64", "arm64"),
                                     ("linux-riscv64", "riscv64", "riscv64")):
            target = targets[profile]
            runner = build / f"linux-{isa}" / ("runner-sha" if profile.endswith("-sha") else "runner")
            product = image.instruction_chunks("BlsFpMulStandard", image.PROFILES[model] + "Instructions",
                                               has_namespace=False)
            inverse = target["fp_inverse"]
            entry, _ = image.region("linux", runner, isa, image.ENTRY, image.SIZES[isa], nm)
            if isa == "x86_64":
                address = entry + target["call_sites"][0] + 1
                name, reason = "wrong-affine-call", "unexpected G1 affine call targets"
            elif isa == "arm64":
                address = entry
                name, reason = "wrong-affine-wrapper", "G1 affine code differs"
            else:
                address = entry + target["callee_deltas"][0] + inverse["exponent_delta"]
                name, reason = "wrong-inverse-exponent", "invalid inverse exponent"
            data = bytearray(runner.read_bytes())
            data[position(data, address)] ^= 1
            mutated = Path(directory) / name
            mutated.write_bytes(data)
            try:
                instructions, _, _ = image.inspect(mutated, "linux", isa, model, inverse, product, nm, objdump)
                image.require(image.BINDER.sha256(b"".join(instructions)) == target["code_sha256"],
                              "G1 affine code differs")
            except ValueError as error:
                if reason not in str(error):
                    raise
            else:
                raise ValueError(f"{name} mutation accepted")
            print(f"PASS rejected {name} mutation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

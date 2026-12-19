"""Reject mutated P-256 projective caller argument and target instructions."""
import argparse
from importlib import import_module
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_bls_fp6_neg_linked_images import region


def check(build, operation):
    proof = import_module(f"check_p256_point_{operation}_linked_images")
    for isa, size in (("arm64", 364), ("riscv64", 344), ("x86_64", 504)):
        path = build / f"linux-{isa}/runner"
        base, body = region("linux", path, isa, "crypto_p256_point_mul", size, "llvm-nm")
        callers = [(base, body, proof.CALLER)]
        if operation == "add":
            verify, code = proof.verification_body(path, "linux", isa, "llvm-nm")
            callers.append((verify, code, proof.VERIFY))
        for base, body, sites in callers:
            site, pattern = sites[isa]
            target = base + proof.decode_call(isa, body, site)
            proof.verify_call(isa, base, body, target, *([sites] if operation == 'add' else []))
            for pos in (site - len(bytes.fromhex(pattern)), site + (1 if isa == "x86_64" else 3)):
                changed = bytearray(body)
                changed[pos] ^= 1
                try:
                    proof.verify_call(isa, base, changed, target, *([sites] if operation == 'add' else []))
                except ValueError:
                    continue
                raise ValueError(f"{isa} accepted mutation at {pos}")
        if operation == "add":
            print(f"{isa}: rejected setup and target mutations in both callers")
        else:
            print(f"{isa}: rejected setup and target mutations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--operation", choices=("double", "add"), required=True)
    args = parser.parse_args()
    check(args.build, args.operation)

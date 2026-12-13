"""Reject isolated mutations to the ChaCha20 XOR entry, call, status, return and Sail fetch suffix."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_chacha20_xor_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position

CASES = {
    "arm64": ("entry", "child call", "success status", "return"),
    "x86_64": ("entry", "child call", "success status", "return"),
    "riscv64": ("entry", "child call", "success status", "return", "fetch suffix"),
}


def check(build, root):
    models = image.recorded_chunks((root / image.IMAGE).read_text())
    with TemporaryDirectory(prefix="chacha20-xor-mutations-") as scratch:
        for isa, cases in CASES.items():
            original = build / f"linux-{isa}" / "runner"
            chunks = models[isa, "xor"]
            child = models[isa, "block"]
            base, info = image.inspect("linux", isa, original, "llvm-nm", chunks, child)
            offsets = {
                "entry": 0,
                "return": info["code_bytes"] - len(chunks[-1]),
                "child call": info["call_offset"],
                "success status": {"x86_64": 0x8f, "arm64": 0xc0, "riscv64": 0x96}[isa],
                "fetch suffix": info["code_bytes"],
            }
            for kind in cases:
                data = bytearray(original.read_bytes())
                data[position(data, base + offsets[kind])] ^= 1
                candidate = Path(scratch) / f"{isa}-{kind.replace(' ', '-')}"
                candidate.write_bytes(data)
                reason = {"fetch suffix": "return fetch suffix"}.get(
                    kind, "linked ChaCha20 XOR differs")
                try:
                    image.inspect("linux", isa, candidate, "llvm-nm", chunks, child)
                except ValueError as error:
                    if reason not in str(error):
                        raise
                    print(f"PASS rejected {isa} {kind} mutation")
                else:
                    raise ValueError(f"{isa} {kind} mutation was accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=image.ROOT / "build")
    parser.add_argument("--source-root", type=Path, default=image.ROOT)
    args = parser.parse_args()
    check(args.build, args.source_root)

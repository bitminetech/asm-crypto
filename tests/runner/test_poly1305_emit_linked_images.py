#!/usr/bin/env python3
"""Reject isolated linked emitter body and return-fetch changes."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_poly1305_emit_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


def check(build, root):
    model = image.poly.recorded_chunks((root / image.poly.IMAGE).read_text())
    with TemporaryDirectory() as temporary:
        for isa in ("arm64", "x86_64", "riscv64"):
            original = build / f"linux-{isa}" / "runner"
            image.inspect(original, "linux", isa, "llvm-nm", model)
            size = sum(map(len, model[isa, "emit"]))
            address, _ = image.linked.region("linux", original, isa, image.LEAF, size, "llvm-nm")
            changes = [("entry", 0, "emitter bytes"),
                       ("status", size - sum(map(len, model[isa, "emit"][-2:])), "emitter bytes")]
            if isa == "riscv64":
                changes.append(("return-fetch-suffix", size, "unexpected RISC-V return fetch suffix"))
            for kind, offset, reason in changes:
                content = bytearray(original.read_bytes())
                content[position(content, address + offset)] ^= 1
                mutated = Path(temporary) / f"{isa}-{kind}"
                mutated.write_bytes(content)
                try:
                    image.inspect(mutated, "linux", isa, "llvm-nm", model)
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

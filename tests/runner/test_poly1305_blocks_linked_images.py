#!/usr/bin/env python3
"""Reject isolated linked blocks routine, caller and return-fetch changes."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_poly1305_blocks_linked_images as image
from test_bls_fp2_mul_fp_standard_linked_images import position


CONTROL = {"arm64": 0x14, "x86_64": 0x0E, "riscv64": 0x02}
STATUS = {"arm64": 0xD4, "x86_64": 0x100, "riscv64": 0xDE}


def check(build, root):
    model = image.poly.recorded_chunks((root / image.poly.IMAGE).read_text())
    with TemporaryDirectory() as temporary:
        for isa in ("arm64", "x86_64", "riscv64"):
            original = build / f"linux-{isa}" / "runner"
            image.inspect(original, "linux", isa, "llvm-nm", model)
            size = sum(map(len, model[isa, "blocks"]))
            address, _ = image.linked.region("linux", original, isa, image.LEAF, size, "llvm-nm")
            caller = image.poly.ROUTINES["mac"][0]
            _, machine, _ = image.poly.TARGETS[isa]
            mac = image.poly.read_images(original, "llvm-nm", machine, 0, 0, {"mac": (caller, "T")})["mac"][0]
            changes = [
                ("entry", address, "blocks routine bytes"),
                ("control", address + CONTROL[isa], "blocks routine bytes"),
                ("status", address + STATUS[isa], "blocks routine bytes"),
                ("mac-call", mac + image.CALL_SITES[isa]["mac"][0], "instruction bytes differ"),
            ]
            if isa == "riscv64":
                changes.append(("return-fetch-suffix", address + size, "unexpected RISC-V return fetch suffix"))
            for kind, location, reason in changes:
                content = bytearray(original.read_bytes())
                content[position(content, location)] ^= 1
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

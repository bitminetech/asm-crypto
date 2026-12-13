#!/usr/bin/env python3
"""Reject modified count loads, multiply calls, production callers and Sail fetch bytes."""

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_shift_vals_linked_images as binder
from test_bls_key_validate_point_linked_mutations import mutate_instruction
from test_kzg_blob_to_poly_linked_mutations import mutate_text, rejects

NM = "llvm-nm"
OBJDUMP = "llvm-objdump"
COUNT_LOAD = {"arm64": 0x20, "x86_64": 0x11, "riscv64": 0x1E}
INTERPOLATE_SETUP = {"arm64": 12, "x86_64": 17, "riscv64": 12}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=binder.ROOT / "build")
    args = parser.parse_args()
    build = args.build
    _, models = binder.mul.verify(build, NM, OBJDUMP, "ld.lld", "lld-link", "ld64.lld")
    with TemporaryDirectory(prefix="shift-vals-mutations-") as directory:
        scratch = Path(directory)
        for isa, (_, size, calls, _) in binder.LAYOUT.items():
            folder = build / f"linux-{isa}"
            for tag in (("",) if isa == "riscv64" else ("", "-sha")):
                name = isa + tag
                runner = folder / f"runner{tag}"
                member = "bls12381x.o" if isa == "x86_64" and tag else "bls12381.o"
                obj = folder / member
                raw_size = size + (8 if isa == "riscv64" else 0)
                raw_entry = binder.pow_images.find_local(obj, binder.ENTRY, NM, raw_size)
                entry = binder.pow_images.find_local(runner, binder.ENTRY, NM, size)
                code, _ = binder.linked(runner, "linux", isa, NM, OBJDUMP, models[isa])
                changed = scratch / "member.o"
                mutate_text(obj, changed, raw_entry + COUNT_LOAD[isa])
                reason = "bytes differ" if isa == "riscv64" else "object differs"
                rejects(lambda: binder.provenance(changed, "linux", isa, code, NM, OBJDUMP), reason)
                print(f"PASS {name} count load")

                changed = scratch / "runner"
                for call in calls:
                    displacement = 1 if isa == "x86_64" else 2 if isa == "riscv64" else 0
                    mutate_instruction(runner, changed, entry + call + displacement)
                    rejects(lambda: binder.linked(changed, "linux", isa, NM, OBJDUMP, models[isa]),
                            "FrMul call target differs")
                print(f"PASS {name} both FrMul call targets")

                coset = binder.pow_images.find_local(runner, binder.COSET, NM)
                forward, forward_setup, inverse, inverse_setup, interpolate_site = binder.SITES[isa]
                interpolate = binder.pow_images.find_local(runner, binder.INTERPOLATE, NM)
                for address, message in (
                    (coset + forward - len(bytes.fromhex(forward_setup)), "coset forward call registers differ"),
                    (coset + inverse - len(bytes.fromhex(inverse_setup)), "coset inverse call registers differ"),
                    (interpolate + interpolate_site - INTERPOLATE_SETUP[isa], "interpolation state"),
                ):
                    mutate_instruction(runner, changed, address)
                    rejects(lambda: binder.caller_bindings(changed, "linux", isa, NM, entry), message)
                print(f"PASS {name} all three production caller argument setups")

                if isa == "riscv64":
                    mutate_instruction(runner, changed, entry + size)
                    rejects(lambda: binder.linked(changed, "linux", isa, NM, OBJDUMP, models[isa]),
                            "compressed-return fetch suffix differs")
                    print(f"PASS {name} Sail fetch suffix")


if __name__ == "__main__":
    main()

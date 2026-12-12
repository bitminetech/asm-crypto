#!/usr/bin/env python3
"""Reject changes to the actual linked domain calls, bytes and fetch suffix."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_domain_linked_images as domain

NM = "llvm-nm"
OBJDUMP = "llvm-objdump"


def mutate_text(source, target, code, offset):
    data = bytearray(source.read_bytes())
    index = data.find(code)
    if index < 0 or data.find(code, index + 1) >= 0:
        raise ValueError(f"{source}: expected a unique executable domain image")
    data[index + offset] ^= 1
    target.write_bytes(data)


def reject(check, reason):
    try:
        check()
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise AssertionError(f"mutation was accepted; expected {reason}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=domain.ROOT / "build")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="kzg-domain-mutations-") as directory:
        for isa, (_, size, sites) in domain.LAYOUT.items():
            runner = args.build / f"linux-{isa}" / "runner"
            changed = Path(directory) / isa
            entry = domain.native.find_local(runner, domain.SYMBOL, NM, size)
            code = domain.native.code_at(runner, "linux", isa, entry, size + (2 if isa == "riscv64" else 0), domain.SYMBOL)
            # Read the exact child sizes from the linked ELF's symbol table.
            rows = subprocess.check_output([NM, "--print-size", "--radix=x", runner], text=True).splitlines()
            lengths = {fields[-1]: int(fields[1], 16) for row in rows
                       if len(fields := row.split()) == 4 and fields[-1] in domain.CALLEES}
            images = [[domain.native.code_at(runner, "linux", isa, domain.native.find_local(runner, name, NM),
                                            lengths[name], name)] for name in domain.CALLEES]
            def check():
                return domain.linked(changed, "linux", isa, NM, OBJDUMP, *images)

            for idx, label in enumerate(("roots", "bit-reversal")):
                # Flip an immediate bit while retaining the branch instruction encoding.
                byte = {"arm64": 0, "x86_64": 1, "riscv64": 2}[isa]
                mutate_text(runner, changed, code, sites[idx] + byte)
                reject(check, "domain call does not reach checked")
                print(f"PASS rejected {isa} linked {label} target mutation")
            if isa == "riscv64":
                mutate_text(runner, changed, code, size)
                reject(check, "domain return fetch suffix differs")
                print("PASS rejected riscv64 linked return fetch suffix mutation")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the native runner's private function addresses before distributing it."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def address_rows(source):
    expected = {"crypto_bls_fp2_" + op for op in ("add_compat", "sub_compat", "mul_nr_compat", "neg_legacy")}
    rows = re.findall(r'\{"(crypto_bls_fp2_(?:\w+_compat|neg_legacy))", (0x\w+), (0x\w+), (0x\w+),', source)
    if (len(rows) != len(expected) or {row[0] for row in rows} != expected
            or len(rows) != source.count('{"crypto_bls_fp2_')):
        raise ValueError("expected one runner address for each Fp2 compatibility function")
    return rows


def check(build):
    rows = address_rows((ROOT / "tests/runner/runner.c").read_text())
    for column, isa in enumerate(("x86_64", "arm64", "riscv64"), 1):
        for os in ("linux", "macos", "windows") if isa != "riscv64" else ("linux",):
            for sha in (False, True) if isa != "riscv64" else (False,):
                # Darwin links this single text section on the Mac test host.
                if os == "macos":
                    name = "bls12381x.o" if sha and isa == "x86_64" else "bls12381.o"
                else:
                    name = ("runner-sha" if sha else "runner") + (".exe" if os == "windows" else "")
                path = build / f"{os}-{isa}" / name
                symbols = {}
                for line in subprocess.check_output(["llvm-nm", "-n", path], text=True).splitlines():
                    fields = line.split()
                    if len(fields) == 3 and fields[1] in ("t", "T"):
                        symbols[fields[2].removeprefix("_")] = int(fields[0], 16)
                for row in rows:
                    if symbols["crypto_bls_sk_to_pk"] - symbols[row[0]] != int(row[column], 16):
                        raise ValueError(f"{path}: runner address mismatch for {row[0]}")


if __name__ == "__main__":
    check(ROOT / "build")

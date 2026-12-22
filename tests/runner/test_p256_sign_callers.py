#!/usr/bin/env python3
"""Mutate the setup and displacement of each linked signing or verification call."""
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_p256_sign_linked_images import (
    PREFIX, ROOT, SIZES, TARGETS, calls, chunks, executable, expected_calls, profiles, render,
    require, symbols,
)


def check(build, op="sign"):
    source = (ROOT / f"lean/Models/P256{op.title()}Image.lean").read_text()
    models = {}
    with tempfile.TemporaryDirectory() as tmp:
        for isa in TARGETS:
            models[isa] = {}
            for system, profile, _, binary in profiles(build, Path(tmp), isa):
                if system in models[isa]:
                    continue
                sym = symbols(binary)
                entry = sym[PREFIX + op]
                raw = executable(binary, system, isa, entry, SIZES[op][isa])
                code = chunks(binary, entry, raw, isa, "llvm-objdump")
                branches = calls(code, entry, isa)
                require([addr for _, addr in branches] == [sym[name] for name in expected_calls(op, isa)],
                        f"{profile}: unexpected call sequence")
                pool = sym[PREFIX + "public_key"] + {"arm64": 7312, "x86_64": 9592, "riscv64": 11640}[isa]
                suffix = executable(binary, system, isa, entry + len(raw), 2) if isa == "riscv64" else b""
                models[isa][system] = {op: (code, [i for i, _ in branches],
                                             [a - entry for _, a in branches], pool - entry, suffix)}
    require(render(models, op) == source, f"unmodified {op} image differs")
    for isa in sorted(TARGETS):
        code, sites, *_ = models[isa]["linux"][op]
        offsets = []
        offset = 0
        for part in code:
            offsets.append(offset)
            offset += len(part)
        for site in sites:
            index = offsets.index(site)
            require(index > 0, "missing setup instruction")
            for pos in (index - 1, index):
                original = code[pos]
                changed = bytearray(original)
                changed[-1 if pos != index else {"x86_64": 1, "arm64": 0, "riscv64": 2}[isa]] ^= 1
                code[pos] = bytes(changed)
                try:
                    matched = render(models, op) == source
                except ValueError as exc:
                    require("unexpected " + op + " variant" in str(exc), str(exc))
                    matched = False
                finally:
                    code[pos] = original
                require(not matched, f"{isa}: accepted mutation at {offsets[pos]}")
        print(f"{isa}: rejected {len(sites)} setup and {len(sites)} target mutations")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, nargs="?", default=Path("build"))
    parser.add_argument("--operation", choices=("sign", "verify"), default="sign")
    args = parser.parse_args()
    check(args.build, args.operation)

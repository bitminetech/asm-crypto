#!/usr/bin/env python3
"""Bind the selector, including its Montgomery-one pool, on all 13 profiles."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_g1_add_linked_images as add
import check_bls_fp_mul_linked_images as mul
from check_arm64_artifacts import require

ROOT = Path(__file__).resolve().parents[2]
# Relative to selector entry in the checked Lean image, including the pool slice.
ONE_DELTA = {"arm64": 54176 - 57824, "x86_64": 66784 + 56 - 70384, "riscv64": -3552}


def selected(path, os_name, isa, nm):
    entry, raw = add.region(os_name, path, isa, add.SELECT, add.SELECTOR[isa], nm)
    address = entry + ONE_DELTA[isa]
    if os_name == "linux":
        one = add.double.sub.elf_executable_bytes(path, address, 48)
    else:
        reader = add.BINDER.macho_code_at if os_name == "macos" else add.BINDER.pe_code_at
        one = reader(path, isa, address, 48, leaf="Montgomery one")
    require(one == add.MONTGOMERY_ONE, f"{path}: selector constant target differs")
    if isa == "riscv64":
        add.double.sub.elf_executable_bytes(path, entry + len(raw), 2)
    chunks = add.double.sub.chunks(path, entry, raw, isa, "llvm-objdump")
    require(not add.calls(chunks, entry, isa), f"{path}: selector has calls")
    return raw


def check(build, nm, root):
    report = {}
    source = (root / add.MODEL).read_text()
    with TemporaryDirectory() as tmp:
        for isa in ("arm64", "x86_64", "riscv64"):
            for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                target = f"{os_name}-{isa}"
                folder = build / target
                export = ("_" if os_name == "macos" else "") + add.LEAF
                paths = []
                for fast in ((False,) if isa == "riscv64" else (False, True)):
                    member = "bls12381x.o" if fast and isa == "x86_64" else add.double.add.MEMBER
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    obj = folder / member
                    contents, object_bytes = archive.read_bytes(), obj.read_bytes()
                    if fast and isa == "arm64":
                        import subprocess
                        extracted = subprocess.check_output(["ar", "p", str(archive), member])
                    elif fast:
                        extracted = mul.accelerated_object(contents, member)
                    else:
                        extracted = add.BINDER.archive_object(contents, member)
                    require(extracted == object_bytes, f"{target}: archive member differs")
                    index = add.BINDER.archive_binding(os_name, contents, object_bytes, export.encode(), member)
                    probe = Path(tmp) / (target + ("-sha" if fast else ""))
                    add.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    code = selected(probe, os_name, isa, nm)
                    if os_name != "macos":
                        runner = folder / (("runner-sha.exe" if fast else "runner.exe") if os_name == "windows" else ("runner-sha" if fast else "runner"))
                        require(selected(runner, os_name, isa, nm) == code, f"{target}: runner selector differs")
                    tag = {"arm64": "arm64", "x86_64": "x86", "riscv64": "riscv"}[isa]
                    match = re.search(r"def " + tag + r"SelectInstructions : List \(Array UInt8\) := \[(.*?)\n\]", source, re.S)
                    require(match is not None, f"{target}: missing selector model")
                    modeled = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", match.group(1)))
                    require(code == modeled, f"{target}: selector differs from Lean model")
                    paths.append(code)
                    report[target + ("-sha" if fast else "")] = {
                        "archive_sha256": add.BINDER.sha256(contents),
                        "object_sha256": add.BINDER.sha256(object_bytes),
                        "relink_sha256": add.BINDER.sha256(probe.read_bytes()),
                        "archive_member_offset": index,
                        "selector_sha256": add.BINDER.sha256(code),
                        "montgomery_one_delta": ONE_DELTA[isa],
                        "montgomery_one_sha256": add.BINDER.sha256(add.MONTGOMERY_ONE),
                        **({"runner_sha256": add.BINDER.sha256(runner.read_bytes())} if os_name != "macos" else {}),
                    }
                require(len(paths) == 1 or paths[0] == paths[1], f"{target}: accelerated selector differs")
    require(len(report) == 13, "expected seven baseline and six accelerated profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT), indent=2, sort_keys=True))

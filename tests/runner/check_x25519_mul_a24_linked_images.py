#!/usr/bin/env python3
"""Bind the factor-121665 multiplication leaf to the seven target images."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_curve25519_sub_linked_images import object_code, recorded, symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
SYMBOL = "crypto_x25519_mul_a24"
TABLE = {SYMBOL: (SYMBOL, "t")}
TARGETS = {
    "arm64": ("ARM64", 116, 183, 0xaa64),
    "x86_64": ("X86_64", 109, 62, 0x8664),
    "riscv64": ("RISCV64", 128, 243, None),
}


def check(build, nm="llvm-nm", root=ROOT, objdump="llvm-objdump", linker="ld64.lld"):
    source = (root / "lean/Models/X25519MulA24Image.lean").read_text()
    suffix = re.search(r"^def returnFetchSuffix : BitVec 16 := 0x([0-9a-f]{4})$", source, re.M)
    require(suffix is not None, "missing A24 compressed-return fetch continuation")
    continuation = int(suffix[1], 16).to_bytes(2, "little")
    report = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, size, elf_machine, pe_machine) in TARGETS.items():
            expected = recorded(source, namespace, size)
            supported = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in supported:
                target = f"{os_name}-{isa}"
                directory = build / target
                object_path = directory / "x25519.o"
                archive_path = directory / "libasm-crypto.a"
                archive, obj = archive_path.read_bytes(), object_path.read_bytes()
                require(archive_object(archive, object_path.name) == obj, f"{target}: archive member differs")
                require(object_code(object_path, nm, objdump, SYMBOL, size) == expected,
                        f"{target}: archived A24 instructions differ from Lean")
                public = b"_crypto_x25519" if os_name == "macos" else b"crypto_x25519"
                binding = archive_binding(os_name, archive, obj, public, member_name=object_path.name)
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "linux":
                    extended = {SYMBOL: (size, size + 2)} if isa == "riscv64" else {}
                    address, code = read_images(binary, nm, elf_machine, 0, 0, TABLE, extended=extended)[SYMBOL]
                elif os_name == "windows":
                    address, code = symbol_bytes_pe(binary, pe_machine, size, nm, SYMBOL)
                else:
                    if not binary.is_file():
                        binary = Path(temporary) / target
                        static = [] if Path(linker).name == "ld64.lld" else ["-static"]
                        subprocess.run([linker, "-arch", isa, *static, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", "_crypto_x25519", "-u", "_crypto_x25519",
                                        "-o", binary, archive_path], check=True, capture_output=True)
                    address, code = symbol_bytes_macho(binary, isa, size, nm, SYMBOL)
                require(code[:size] == expected, f"{target}: linked A24 instructions differ from Lean")
                require(code[size:] == (continuation if isa == "riscv64" else b""),
                        f"{target}: linked A24 return-fetch continuation differs from Lean")
                report[target] = {
                    "archive_sha256": sha256(archive),
                    "linked_artifact_sha256": sha256(binary.read_bytes()),
                    "routines": {SYMBOL: {
                        "entry_address": address,
                        "archive_entry": binding,
                        "object_sha256": sha256(obj),
                        "instruction_sha256": sha256(code[:size]),
                        "fetch_suffix": code[size:].hex(),
                    }},
                }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, objdump=args.objdump, linker=args.linker), indent=2, sort_keys=True))

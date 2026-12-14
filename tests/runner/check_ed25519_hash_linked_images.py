#!/usr/bin/env python3
"""Bind the Ed25519 hash entry and its streaming SHA-512 callees."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_ed25519_expand_linked_images import MACHINES, ROOT, read_symbol
from check_sha512_linked_images import check_target
from check_x86_sha256_artifacts import archive_binding
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import direct_call

ENTRY = "crypto_ed25519_hash"
SHA = "crypto_sha512"
MODELS = {"x86_64": "X86Image", "arm64": "ARM64Image", "riscv64": "RISCV64Image"}
SITES = {"x86_64": (74, 90, 101, 112), "arm64": (68, 80, 92, 104), "riscv64": (66, 74, 82, 90)}
SHA_OFFSETS = {
    ("x86_64", "unix"): -3792,
    ("x86_64", "windows"): 30640,
    ("x86_64", "windows-sha"): 30720,
    ("arm64", "unix"): -3344,
    ("arm64", "windows"): 24192,
    ("arm64", "windows-sha"): 24256,
    ("riscv64", "unix"): -4064,
}


def parcels(values):
    return bytes(int(value, 16) for value in values.split(","))


def image(root, isa, os_name, variant):
    source = (root / "lean/Proofs/Ed25519Hash" / f"{MODELS[isa]}.lean").read_text()
    body = source.split("def unixImage", 1)[1].split("\n]", 1)[0]
    instructions = [parcels(row) for row in re.findall(r"^  #\[([^\]]+)\]", body, re.M)]
    require(instructions, f"{isa}: missing hash image")
    if os_name == "windows":
        definition = "windowsShaImage" if variant == "-sha" else "windowsBaselineImage"
        body = source.split(f"def {definition}", 1)[1].split("\n\n", 1)[0]
        substitutions = re.findall(r"^    \|>\.set (\d+) #\[([^\]]+)\]", body, re.M)
        require(len(substitutions) == 4, f"{isa}: missing Windows call parcels")
        for index, values in substitutions:
            index = int(index)
            replacement = parcels(values)
            require(len(replacement) == len(instructions[index]), f"{isa}: changed instruction width")
            instructions[index] = replacement
    suffix = re.search(r"^def fetchSuffix : Array UInt8 := #\[([^\]]+)\]$", source, re.M)
    return instructions, parcels(suffix[1]) if suffix else b""


def check(build, nm="llvm-nm", root=ROOT, *, machlink="ld64.lld"):
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in MACHINES:
            operating_systems = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for os_name in operating_systems:
                directory = build / f"{os_name}-{isa}"
                for variant in (("",) if isa == "riscv64" else ("", "-sha")):
                    target = directory.name + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    binary = directory / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                    public = "_crypto_ed25519_public_key" if os_name == "macos" else "crypto_ed25519_public_key"
                    if os_name == "macos" and not binary.is_file():
                        binary = Path(scratch) / target
                        subprocess.run(
                            [machlink, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                             "-no_uuid", "-e", public, "-u", public, "-o", binary, archive],
                            check=True, capture_output=True,
                        )
                    instructions, suffix = image(root, isa, os_name, variant)
                    expected = b"".join(instructions)
                    entry, actual = read_symbol(binary, isa, os_name, nm, ENTRY, len(expected), "t")
                    require(actual == expected, f"{target}: {ENTRY} differs from Lean")
                    if suffix:
                        require(elf_executable_bytes(binary, entry + len(actual), len(suffix)) == suffix,
                                f"{target}: incorrect fetch continuation")
                    closure = check_target(binary, archive, isa, os_name, nm, root,
                                           member_bytes=(directory / "sha512.o").read_bytes(),
                                           final_constants=True, update_constants=True)
                    sha = closure["routines"][SHA]
                    profile = "windows" + variant if os_name == "windows" else "unix"
                    require(sha["entry_address"] - entry == SHA_OFFSETS[(isa, profile)],
                            f"{target}: incorrect SHA-512 base offset")
                    children = sha["callee_images"]
                    wanted = dict(zip(SITES[isa], (SHA + "_init", SHA + "_update", SHA + "_update", SHA + "_final")))
                    offset = 0
                    calls = {}
                    for instruction in instructions:
                        if direct_call(instruction, isa):
                            require(offset in wanted and entry + decode_call(isa, actual, offset) ==
                                    children[wanted[offset]]["entry_address"],
                                    f"{target}: invalid SHA-512 callee at {offset}")
                            calls[offset] = wanted[offset]
                        offset += len(instruction)
                    require(calls == wanted, f"{target}: SHA-512 call sites differ")
                    member = subprocess.check_output(["llvm-ar", "p", archive, "ed25519.o"])
                    require(member == (directory / "ed25519.o").read_bytes(),
                            f"{target}: archive differs from the checked Ed25519 object")
                    report[target] = {
                        "archive_sha256": closure["archive_sha256"],
                        "archive_entry": archive_binding(os_name, archive.read_bytes(), member,
                                                       public.encode(), member_name="ed25519.o"),
                        "object_sha256": hashlib.sha256(member).hexdigest(),
                        "linked_artifact_sha256": closure["linked_artifact_sha256"],
                        "entry_address": entry,
                        "instruction_sha256": hashlib.sha256(actual).hexdigest(),
                        "size": len(actual),
                        "fetch_suffix": suffix.hex(),
                        "calls": calls,
                        "sha512_closure": sha,
                    }
    require(len(report) == 13 and sum(key.endswith("-sha") for key in report) == 6,
            "Ed25519 hash requires seven baseline and six accelerated profiles")
    return json.loads(json.dumps(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--machlink", default="ld64.lld")
    options = parser.parse_args()
    print(json.dumps(check(options.build, options.nm, machlink=options.machlink), indent=2, sort_keys=True))

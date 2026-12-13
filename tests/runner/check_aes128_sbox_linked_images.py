#!/usr/bin/env python3
"""Check the native AES S-box and its call sites in every linked profile."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import IMAGE, ROOT, ROUTINES, TARGETS, recorded_instructions
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_key_linked_images import PE_MACHINES, call_target
from check_hmac_linked_images import read_images
from check_arm64_artifacts import require
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding


CALLS = {
    "arm64": {"expand": 0x70, "encrypt4": 0x58},
    "x86_64": {"expand": 0xc9, "encrypt4": 0x39},
    "riscv64": {"expand": 0x76, "encrypt4": 0x50},
}
RV_FETCH_SUFFIX = bytes.fromhex("13 00")
RETURN = {"arm64": bytes.fromhex("c0 03 5f d6"), "x86_64": b"\xc3", "riscv64": bytes.fromhex("82 80")}
STATUS = {"arm64": bytes.fromhex("00 00 80 d2"), "x86_64": bytes.fromhex("31 c0"), "riscv64": bytes.fromhex("01 45")}
CALL_IMMEDIATE_BYTE = {"arm64": 0, "x86_64": 1, "riscv64": 3}
MUTATIONS = 66


def profile_text(binary, os, isa, nm, routine, size, suffix=b""):
    symbol, kind = ROUTINES[routine]
    if os == "linux":
        return read_images(binary, nm, TARGETS[isa][1], 0, 0, {routine: (symbol, kind)},
                           extended={routine: (size, size + len(suffix))})[routine]
    if os == "windows":
        return symbol_bytes_pe(binary, PE_MACHINES[isa], size, nm, symbol, symbol_kind=kind)
    return symbol_bytes_macho(binary, isa, size, nm, ("_" if kind == "T" else "") + symbol, symbol_kind=kind)


def validate_image(root, binary, os, isa, nm, instructions):
    namespace = TARGETS[isa][0]
    model = (root / IMAGE).read_text()
    section = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", model, re.M | re.S)
    require(section is not None, f"{isa}: no checked namespace")
    address, _ = profile_text(binary, os, isa, nm, "ctr", len(b"".join(instructions[isa, "ctr"])))
    suffix = RV_FETCH_SUFFIX if isa == "riscv64" else b""
    chunks = instructions[isa, "sbox"]
    require(chunks[-1] == RETURN[isa] and chunks.count(RETURN[isa]) == 1, "AES S-box return instruction differs")
    require(STATUS[isa] in chunks, "AES S-box zero-status instruction differs")
    expected = b"".join(chunks)
    entry, text = profile_text(binary, os, isa, nm, "sbox", len(expected), suffix)
    offset = int(re.search(r"^def sboxOffset : Nat := 0x([0-9a-f]+)$", section[1], re.M)[1], 16)
    require(entry == address + offset and entry % 16 == 0, "AES S-box entry placement differs")
    require(text[:len(expected)] == expected, "AES S-box instruction bytes differ")
    require(text[len(expected):] == suffix, "AES S-box fetch suffix differs")

    callers = {}
    for routine, index in CALLS[isa].items():
        code = b"".join(instructions[isa, routine])
        addr, observed = profile_text(binary, os, isa, nm, routine, len(code))
        require(call_target(isa, observed, index, addr) == entry, f"AES {routine} reaches a different S-box")
        require(observed == code, f"AES {routine} instruction bytes differ")
        callers[routine] = {"address": addr, "call_site": addr + index, "sha256": sha256(observed)}
    return entry, text, callers


def check(build, root=ROOT, nm="llvm-nm", linker="ld64.lld", mutations=False):
    instructions = recorded_instructions((root / IMAGE).read_text())
    reports = {}
    with TemporaryDirectory(prefix="aes-sbox-images-") as tmp:
        scratch = Path(tmp)
        for os in ("linux", "windows", "macos"):
            for isa in ("x86_64", "arm64", "riscv64"):
                if os != "linux" and isa == "riscv64":
                    continue
                for variant in (("",) if isa == "riscv64" else ("", "-sha")):
                    profile = f"{os}-{isa}{variant}"
                    directory = build / f"{os}-{isa}"
                    archive = directory / f"libasm-crypto{variant}.a"
                    archive_data = archive.read_bytes()
                    obj = (directory / "aes.o").read_bytes()
                    require(subprocess.check_output(["llvm-ar", "p", archive, "aes.o"]) == obj, f"{profile}: archive AES member differs")
                    if os == "macos":
                        binary = scratch / profile
                        subprocess.run([linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", "_crypto_aes128_ctr", "-u", "_crypto_aes128_ctr",
                                        "-o", binary, archive], check=True, capture_output=True)
                    else:
                        binary = directory / (f"runner{variant}" + (".exe" if os == "windows" else ""))
                    entry, text, callers = validate_image(root, binary, os, isa, nm, instructions)
                    content = binary.read_bytes()
                    if mutations:
                        pos = content.find(text)
                        require(pos >= 0 and content.find(text, pos + 1) < 0, f"{profile}: ambiguous AES S-box text")
                        chunks = instructions[isa, "sbox"]
                        status_offset = sum(map(len, chunks[:chunks.index(STATUS[isa])]))
                        tests = [(pos, "AES S-box instruction bytes differ"),
                                 (pos + status_offset, "AES S-box instruction bytes differ"),
                                 (pos + sum(map(len, chunks)) - 1, "AES S-box instruction bytes differ")]
                        if isa == "riscv64":
                            tests.append((pos + len(text) - 1, "AES S-box fetch suffix differs"))
                        for parent, call_offset in CALLS[isa].items():
                            caller = b"".join(instructions[isa, parent])
                            member = content.find(caller)
                            require(member >= 0 and content.find(caller, member + 1) < 0,
                                    f"{profile}: ambiguous AES {parent} text")
                            tests.append((member + call_offset + CALL_IMMEDIATE_BYTE[isa],
                                          f"AES {parent} reaches a different S-box"))
                        for index, expected_error in tests:
                            altered = scratch / f"{profile}.mutant"
                            changed = index
                            altered.write_bytes(content[:changed] + bytes([content[changed] ^ 1]) + content[changed + 1:])
                            try:
                                validate_image(root, altered, os, isa, nm, instructions)
                            except ValueError as error:
                                require(str(error) == expected_error, f"mutation rejected by the wrong gate: {error}")
                            else:
                                raise ValueError(f"{profile}: AES S-box mutation at {index} accepted")
                    symbol = b"_crypto_aes128_ctr" if os == "macos" else b"crypto_aes128_ctr"
                    reports[profile] = {
                        "address": entry, "image_sha256": sha256(text), "linked_sha256": sha256(content),
                        "archive_sha256": sha256(archive_data), "object_sha256": sha256(obj),
                        "archive_entry": archive_binding(os, archive_data, obj, symbol, "aes.o"),
                        "callers": callers,
                    }
    require(len(reports) == 13, "AES S-box profile coverage differs")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.root, mutations=args.mutations), indent=2, sort_keys=True))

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
from check_aes128_ctr_linked_images import IMAGE, LITERAL_ANCHOR, ROOT, ROUTINES, TARGETS, recorded_instructions
from check_bls_fp6_neg_linked_images import relink
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_key_linked_images import PE_MACHINES, call_target
from check_hmac_linked_images import read_images
from check_arm64_artifacts import require
from check_keccak_linked_images import sha256
from check_x86_sha256_artifacts import archive_binding


CALLS = {
    "arm64": {"expand": 0x70, "encrypt4": 0x58},
    "x86_64": {"expand": 0xce, "encrypt4": 0x3e},
    "riscv64": {"expand": 0x7c, "encrypt4": 0x56},
}
RV_FETCH_SUFFIXES = {
    routine: bytes.fromhex(suffix) for routine, suffix in (
        ("ctr", "1300"), ("expand", "7171"), ("ctrXor", "1300"),
        ("encrypt4", "0100"), ("bitslice", "1300"), ("sbox", "1300"), ("mix", "0100")
    )
}
RETURN = {"arm64": bytes.fromhex("c0 03 5f d6"), "x86_64": b"\xc3", "riscv64": bytes.fromhex("82 80")}
STATUS = {"arm64": bytes.fromhex("00 00 80 d2"), "x86_64": bytes.fromhex("31 c0"), "riscv64": bytes.fromhex("01 45")}
CALL_IMMEDIATE_BYTE = {"arm64": 0, "x86_64": 1, "riscv64": 3}
MUTATIONS = 80


def profile_text(binary, os, isa, nm, routine, size, suffix=b""):
    symbol, kind = LITERAL_ANCHOR if routine == "anchor" else ROUTINES[routine]
    return profile_symbol_text(binary, os, isa, nm, routine, symbol, kind, size, suffix)


def profile_symbol_text(binary, os, isa, nm, routine, symbol, kind, size, suffix=b""):
    if os == "linux":
        return read_images(binary, nm, TARGETS[isa][1], 0, 0, {routine: (symbol, kind)},
                           extended={routine: (size, size + len(suffix))})[routine]
    if os == "windows":
        return symbol_bytes_pe(binary, PE_MACHINES[isa], size + len(suffix), nm, symbol, symbol_kind=kind)
    return symbol_bytes_macho(binary, isa, size + len(suffix), nm, ("_" if kind == "T" else "") + symbol, symbol_kind=kind)


def validate_image(root, binary, os, isa, nm, instructions):
    namespace = TARGETS[isa][0]
    model = (root / IMAGE).read_text()
    section = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", model, re.M | re.S)
    require(section is not None, f"{isa}: no checked namespace")
    address, _ = profile_text(binary, os, isa, nm, "ctr", len(b"".join(instructions[isa, "ctr"])))
    suffix = RV_FETCH_SUFFIXES["sbox"] if isa == "riscv64" else b""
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



def validate_required_image(source, binary, system, isa, nm, instructions):
    """Bind every mapped routine required by CtrCodeLoaded, plus RV64 fetch tails."""
    namespace, _, anchor_size, literal_start, literal_size = TARGETS[isa]
    model = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
    require(model is not None, f"{isa}: no checked image namespace")

    def offset(name):
        value = re.search(rf"^def {name}Offset : Nat := 0x([0-9a-f]+)$", model[1], re.M)
        require(value is not None, f"{isa}: missing {name} offset")
        return int(value[1], 16)

    base, _ = profile_text(binary, system, isa, nm, "ctr", sum(map(len, instructions[isa, "ctr"])))
    ranges = {}
    for name in ROUTINES:
        expected = b"".join(instructions[isa, name])
        suffix = RV_FETCH_SUFFIXES[name] if isa == "riscv64" else b""
        address, actual = profile_text(binary, system, isa, nm, name, len(expected), suffix)
        require(address - base == offset(name) and actual == expected + suffix,
                f"{binary.name}: required AES {name} mapping or fetch suffix differs")
        ranges[name] = {"offset": address - base, "size": len(actual), "sha256": sha256(actual)}
    literal_line = re.search(r"^def literals : Array UInt8 := #\[([^\]]+)\]$", model[1], re.M)
    require(literal_line is not None, f"{isa}: missing AES literals")
    expected = bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})", literal_line[1]))
    anchor, tail = profile_text(binary, system, isa, nm, "anchor", anchor_size,
                                bytes(literal_start + literal_size - anchor_size))
    actual = tail[literal_start:literal_start + literal_size]
    require(anchor + literal_start - base == offset("literals") and actual == expected,
            f"{binary.name}: required AES literal mapping differs")
    ranges["literals"] = {"offset": offset("literals"), "size": len(actual), "sha256": sha256(actual)}
    return ranges


def check(build, root=ROOT, nm="llvm-nm", linker="ld64.lld", mutations=False, *,
          validate_entry=validate_image, extra_mutations=None, verify_relinked_entries=False):
    source = (root / IMAGE).read_text()
    instructions = recorded_instructions(source)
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
                    probe = scratch / (profile + ".archive-linked")
                    symbol = "_crypto_aes128_ctr" if os == "macos" else "crypto_aes128_ctr"
                    relink(isa, os, archive.resolve(), probe, symbol, "ld.lld", "lld-link", linker)
                    binary = probe if os == "macos" else (
                        directory / (f"runner{variant}" + (".exe" if os == "windows" else ""))
                    )
                    mapped = validate_required_image(source, binary, os, isa, nm, instructions)
                    if binary != probe:
                        relinked = validate_required_image(source, probe, os, isa, nm, instructions)
                        require(relinked == mapped, f"{profile}: runner AES image differs from the archive relink")
                    entry, text, callers = validate_entry(root, binary, os, isa, nm, instructions)
                    if verify_relinked_entries and binary != probe:
                        linked_entry, linked_text, linked_callers = validate_entry(root, probe, os, isa, nm, instructions)
                        def normalized(records, anchor):
                            return {name: {"offset": record["address"] - anchor,
                                           "call_sites": [pc - anchor for pc in record["call_sites"]],
                                           "sha256": record["sha256"]}
                                    for name, record in records.items()}
                        require(linked_text == text and
                                normalized(linked_callers, linked_entry) == normalized(callers, entry),
                                f"{profile}: runner entry or caller differs from archive relink")
                    content = binary.read_bytes()
                    if mutations and extra_mutations is not None:
                        def validate_altered(path):
                            return validate_entry(root, path, os, isa, nm, instructions)
                        def validate_mapping(path):
                            return validate_required_image(source, path, os, isa, nm, instructions)
                        extra_mutations(content, text, instructions, scratch / f"{profile}.mutant", isa,
                                        validate_altered, validate_mapping)
                    elif mutations:
                        def reject(index, reason, validate):
                            altered = scratch / f"{profile}.mutant"
                            altered.write_bytes(content[:index] + bytes([content[index] ^ 1]) + content[index + 1:])
                            try:
                                validate(altered)
                            except ValueError as error:
                                require(str(error) == reason, f"mutation rejected by the wrong gate: {error}")
                            else:
                                raise ValueError(f"{profile}: AES image mutation at {index} accepted")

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
                            reject(index, expected_error,
                                   lambda path: validate_image(root, path, os, isa, nm, instructions))
                        other = b"".join(instructions[isa, "bitslice"])
                        if isa == "riscv64":
                            other += RV_FETCH_SUFFIXES["bitslice"]
                        start = content.find(other)
                        require(start >= 0 and content.find(other, start + 1) < 0, f"{profile}: ambiguous bitslice bytes")
                        offsets = [start, start + len(other) - 1] if isa == "riscv64" else [start]
                        for index in offsets:
                            reject(index, f"{profile}.mutant: required AES bitslice mapping or fetch suffix differs",
                                   lambda path: validate_required_image(source, path, os, isa, nm, instructions))
                    reports[profile] = {
                        "address": entry, "image_sha256": sha256(text), "linked_sha256": sha256(content),
                        "archive_sha256": sha256(archive_data), "object_sha256": sha256(obj),
                        "archive_entry": archive_binding(os, archive_data, obj, symbol.encode(), "aes.o"),
                        "callers": callers, "required_image": mapped, "archive_relink_sha256": sha256(probe.read_bytes()),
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

#!/usr/bin/env python3
"""Verify the linked AES round-stage bytes and the real Encrypt4 caller."""
import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import IMAGE, ROOT, TARGETS
from check_aes128_sbox_linked_images import (
    CALL_IMMEDIATE_BYTE, RETURN, RV_FETCH_SUFFIXES, STATUS, check, profile_text, require, sha256,
)
from check_hmac_key_linked_images import call_target

SELECTOR_LOAD = {
    "arm64": bytes.fromhex("42 00 40 f9"),
    "x86_64": bytes.fromhex("48 8b 12"),
    "riscv64": bytes.fromhex("10 62"),
}
CALL = {"arm64": 0x74, "x86_64": 0x64, "riscv64": 0x76}
MUTATIONS = 66


def validate(root, binary, os, isa, nm, instructions):
    namespace = TARGETS[isa][0]
    source = (root / IMAGE).read_text()
    model = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
    require(model is not None, f"{isa}: missing AES image namespace")
    offset = re.search(r"^def mixOffset : Nat := 0x([0-9a-f]+)$", model[1], re.M)
    require(offset is not None, f"{isa}: missing AES Mix offset")
    base, _ = profile_text(binary, os, isa, nm, "ctr", sum(map(len, instructions[isa, "ctr"])))
    chunks = instructions[isa, "mix"]
    require(chunks[0] == SELECTOR_LOAD[isa], "AES Mix selector load differs")
    require(chunks[-3] == STATUS[isa], "AES Mix zero-status instruction differs")
    require(chunks[-1] == RETURN[isa] and chunks.count(RETURN[isa]) == 1, "AES Mix return differs")
    expected = b"".join(chunks)
    suffix = RV_FETCH_SUFFIXES["mix"] if isa == "riscv64" else b""
    entry, text = profile_text(binary, os, isa, nm, "mix", len(expected), suffix)
    require(entry - base == int(offset[1], 16) and entry % 16 == 0, "AES Mix entry placement differs")
    require(text[:len(expected)] == expected, "AES Mix instruction bytes differ")
    require(text[len(expected):] == suffix, "AES Mix fetch suffix differs")
    caller = b"".join(instructions[isa, "encrypt4"])
    address, body = profile_text(binary, os, isa, nm, "encrypt4", len(caller))
    require(call_target(isa, body, CALL[isa], address) == entry, "AES Encrypt4 reaches a different Mix entry")
    require(body == caller, "AES Encrypt4 instruction bytes differ")
    return entry, text, {"encrypt4": {"address": address, "call_sites": [address + CALL[isa]], "sha256": sha256(body)}}


def mutations(content, text, instructions, target, isa, validate_entry, validate_mapping):
    def unique(data):
        start = content.find(data)
        require(start >= 0 and content.find(data, start + 1) == -1, "ambiguous AES text in mutation input")
        return start

    def reject(index, reason, gate):
        target.write_bytes(content[:index] + bytes([content[index] ^ 1]) + content[index + 1:])
        try:
            gate(target)
        except ValueError as error:
            require(str(error) == reason, f"mutation rejected by the wrong gate: {error}")
        else:
            raise ValueError(f"AES Mix image mutation at {index} accepted")

    start = unique(text)
    chunks = instructions[isa, "mix"]
    for off in (0, sum(map(len, chunks[:-3])), sum(map(len, chunks)) - 1):
        reject(start + off, "AES Mix instruction bytes differ", validate_entry)
    if isa == "riscv64":
        reject(start + len(text) - 1, "AES Mix fetch suffix differs", validate_entry)
    caller = unique(b"".join(instructions[isa, "encrypt4"]))
    reject(caller + CALL[isa] + CALL_IMMEDIATE_BYTE[isa], "AES Encrypt4 reaches a different Mix entry", validate_entry)
    other = b"".join(instructions[isa, "sbox"])
    if isa == "riscv64":
        other += RV_FETCH_SUFFIXES["sbox"]
    reject(unique(other), f"{target.name}: required AES sbox mapping or fetch suffix differs", validate_mapping)


def verify(build, root=ROOT, check_mutations=False):
    return check(build, root, mutations=check_mutations, validate_entry=validate, extra_mutations=mutations)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(verify(args.build, args.root, args.mutations), indent=2, sort_keys=True))

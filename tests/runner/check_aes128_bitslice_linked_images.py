#!/usr/bin/env python3
"""Check the AES bitslice entry, all five callers, and mapped linked bytes."""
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


CALLS = {
    "arm64": {"expand": (0x68, 0x7c, 0xcc), "encrypt4": (0x2c, 0x8c)},
    "x86_64": {"expand": (0xc1, 0xe2, 0x153), "encrypt4": (0x1e, 0x7c)},
    "riscv64": {"expand": (0x76, 0x8a, 0xf6), "encrypt4": (0x2a, 0x8c)},
}
DIRECTION_LOAD = {
    "arm64": bytes.fromhex("21 00 40 f9"),
    "x86_64": bytes.fromhex("48 8b 36"),
    "riscv64": bytes.fromhex("8c 61"),
}
BRANCHES = {
    "arm64": ((0x20, 0xe4), (0x264, 0x328)),
    "x86_64": ((0x2d, 0x177), (0x402, 0x54c)),
    "riscv64": ((0x76, 0x170), (0x350, 0x44a)),
}
MUTATIONS = 157


def signed(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def branch_target(isa, code, offset):
    if isa == "arm64":
        word = int.from_bytes(code[offset:offset + 4], "little")
        if word & 0xFE000000 == 0xB4000000:
            return offset + 4 * signed((word >> 5) & 0x7FFFF, 19)
    elif isa == "x86_64":
        if code[offset:offset + 2] in (b"\x0f\x84", b"\x0f\x85"):
            return offset + 6 + int.from_bytes(code[offset + 2:offset + 6], "little", signed=True)
    else:
        word = int.from_bytes(code[offset:offset + 2], "little")
        if word & 0xC003 == 0xC001:
            displacement = ((word >> 12) & 1) << 8
            displacement |= ((word >> 10) & 3) << 3
            displacement |= ((word >> 5) & 3) << 6
            displacement |= ((word >> 3) & 3) << 1
            displacement |= ((word >> 2) & 1) << 5
            return offset + signed(displacement, 9)
    return None


def validate_branches(isa, body, chunks):
    starts = set()
    offset = 0
    for chunk in chunks:
        starts.add(offset)
        offset += len(chunk)
    observed = tuple((offset, target) for offset in sorted(starts)
                     if (target := branch_target(isa, body, offset)) is not None)
    require(observed == BRANCHES[isa], "AES bitslice branch destinations differ")
    require(all(target in starts and offset < target for offset, target in observed),
            "AES bitslice branch leaves the forward path to return")


def validate(root, binary, os, isa, nm, instructions):
    namespace = TARGETS[isa][0]
    source = (root / IMAGE).read_text()
    model = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
    require(model is not None, f"{isa}: missing AES image namespace")
    offset = re.search(r"^def bitsliceOffset : Nat := 0x([0-9a-f]+)$", model[1], re.M)
    require(offset is not None, f"{isa}: missing AES bitslice offset")

    base, _ = profile_text(binary, os, isa, nm, "ctr", sum(map(len, instructions[isa, "ctr"])))
    chunks = instructions[isa, "bitslice"]
    require(chunks.count(DIRECTION_LOAD[isa]) == 1, "AES bitslice direction load differs")
    require(chunks.count(STATUS[isa]) == 1, "AES bitslice zero-status instruction differs")
    require(chunks[-1] == RETURN[isa] and chunks.count(RETURN[isa]) == 1, "AES bitslice return differs")
    code = b"".join(chunks)
    suffix = RV_FETCH_SUFFIXES["bitslice"] if isa == "riscv64" else b""
    entry, text = profile_text(binary, os, isa, nm, "bitslice", len(code), suffix)
    require(entry - base == int(offset[1], 16) and entry % 16 == 0, "AES bitslice entry placement differs")
    validate_branches(isa, text[:len(code)], chunks)
    require(text[:len(code)] == code, "AES bitslice instruction bytes differ")
    require(text[len(code):] == suffix, "AES bitslice fetch suffix differs")

    callers = {}
    for routine, offsets in CALLS[isa].items():
        expected = b"".join(instructions[isa, routine])
        address, body = profile_text(binary, os, isa, nm, routine, len(expected))
        require(all(call_target(isa, body, index, address) == entry for index in offsets),
                f"AES {routine} reaches a different bitslice entry")
        require(body == expected, f"AES {routine} instruction bytes differ")
        callers[routine] = {"address": address, "call_sites": [address + i for i in offsets], "sha256": sha256(body)}
    return entry, text, callers


def mutations(content, text, instructions, target, isa, validate_entry, validate_mapping):
    def unique(block):
        start = content.find(block)
        require(start >= 0 and content.find(block, start + 1) == -1, "ambiguous AES text in mutation input")
        return start

    def reject(index, reason, gate):
        target.write_bytes(content[:index] + bytes([content[index] ^ 1]) + content[index + 1:])
        try:
            gate(target)
        except ValueError as error:
            require(str(error) == reason, f"mutation rejected by the wrong gate: {error}")
        else:
            raise ValueError(f"AES bitslice image mutation at {index} accepted")

    chunks = instructions[isa, "bitslice"]
    start = unique(text)
    offsets = [0, sum(map(len, chunks)) - 1]
    offsets.extend(sum(map(len, chunks[:chunks.index(op)])) for op in (DIRECTION_LOAD[isa], STATUS[isa]))
    for offset in offsets:
        reject(start + offset, "AES bitslice instruction bytes differ", validate_entry)
    for branch, _ in BRANCHES[isa]:
        reject(start + branch + {"arm64": 1, "x86_64": 2, "riscv64": 0}[isa],
               "AES bitslice branch destinations differ", validate_entry)
    if isa == "riscv64":
        reject(start + len(text) - 1, "AES bitslice fetch suffix differs", validate_entry)
    for routine, offsets in CALLS[isa].items():
        caller = unique(b"".join(instructions[isa, routine]))
        for call in offsets:
            reject(caller + call + CALL_IMMEDIATE_BYTE[isa],
                   f"AES {routine} reaches a different bitslice entry", validate_entry)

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

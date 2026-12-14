#!/usr/bin/env python3
"""Bind AES-128 key expansion, its nested calls and its production callers."""

import argparse
from functools import partial
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import IMAGE, ROOT, TARGETS
from check_aes128_sbox_linked_images import (
    CALL_IMMEDIATE_BYTE, RETURN, RV_FETCH_SUFFIXES, check, profile_symbol_text, profile_text, require, sha256,
)
from check_hmac_key_linked_images import call_target

# Static sites. The final Bitslice site repeats for all eleven schedule slots.
NESTED = {
    "arm64": ((0x68, "bitslice"), (0x70, "sbox"), (0x7c, "bitslice"), (0xcc, "bitslice")),
    "x86_64": ((0xc1, "bitslice"), (0xce, "sbox"), (0xe2, "bitslice"), (0x153, "bitslice")),
    "riscv64": ((0x76, "bitslice"), (0x7c, "sbox"), (0x8a, "bitslice"), (0xf6, "bitslice")),
}
CTR = {"arm64": 0x54, "x86_64": 0x3c, "riscv64": 0x5c}
GCM = {"gcm_ae": "AES128GCMAE", "gcm_ad": "AES128GCMAD"}
MUTATIONS = 131


def namespace(source, isa):
    name = TARGETS[isa][0]
    model = re.search(rf"^namespace {name}\n(.*?)^end {name}$", source, re.M | re.S)
    require(model is not None, f"{isa}: missing checked image namespace")
    return model[1]


def model_offset(source, name):
    offset = re.search(rf"^def {name}Offset : Nat := 0x([0-9a-f]+)$", source, re.M)
    require(offset is not None, f"missing {name} offset in image model")
    return int(offset[1], 16)


def gcm_model(root, isa, name):
    block = namespace((root / f"lean/Models/{GCM[name]}Image.lean").read_text(), isa)
    match = re.search(r"^def instructions : List \(Array UInt8\) := \[\n(.*?)^\]$", block, re.M | re.S)
    first_site = re.search(r"^def callSites : List Nat := \[(\d+),", block, re.M)
    require(match is not None and first_site is not None, f"{name}: missing instructions or call sites")
    expected = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})", match[1]))
    return expected, int(first_site[1]), model_offset(block, "expand")


def validate(root, binary, system, isa, nm, instructions):
    model = namespace((root / IMAGE).read_text(), isa)

    def body(name, suffix=b""):
        return profile_text(binary, system, isa, nm, name, sum(map(len, instructions[isa, name])), suffix)

    base, ctr = body("ctr")
    chunks = instructions[isa, "expand"]
    require(chunks[-1] == RETURN[isa] and chunks.count(RETURN[isa]) == 1, "AES expansion return differs")
    expected = b"".join(chunks)
    suffix = RV_FETCH_SUFFIXES["expand"] if isa == "riscv64" else b""
    entry, text = body("expand", suffix)
    require(entry - base == model_offset(model, "expand") and entry % 16 == 0, "AES expansion entry placement differs")
    if isa == "riscv64":
        literal = base + model_offset(model, "literals")
        require(literal % 8 == 2 and (literal + 14) % 8 == (literal + 22) % 8 == 0,
                "AES expansion RV64 literal or direction placement differs")
    callees = {name: body(name)[0] for name in ("bitslice", "sbox")}
    for index, name in NESTED[isa]:
        require(call_target(isa, text, index, entry) == callees[name], f"AES expansion {name} call at {index:#x} differs")
    require(text[:len(expected)] == expected, "AES expansion instruction bytes differ")
    require(text[len(expected):] == suffix, "AES expansion fetch suffix differs")
    require(call_target(isa, ctr, CTR[isa], base) == entry, "AES CTR reaches a different expansion")
    callers = {"ctr": {"address": base, "call_sites": [base + CTR[isa]], "sha256": sha256(ctr)}}
    for name in GCM:
        ref, index, offset = gcm_model(root, isa, name)
        addr, code = profile_symbol_text(binary, system, isa, nm, name, f"crypto_aes128_{name}", "T", len(ref))
        require(entry - addr == offset and call_target(isa, code, index, addr) == entry,
                f"AES {name} reaches a different expansion")
        require(code == ref, f"AES {name} instruction bytes differ")
        callers[name] = {"address": addr, "call_sites": [addr + index], "sha256": sha256(code)}
    return entry, text, callers


def mutations(root, content, text, instructions, target, isa, validate_entry, validate_mapping):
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
            raise ValueError(f"AES expansion image mutation at {index} accepted")

    start = unique(text)
    size = sum(map(len, instructions[isa, "expand"]))
    immediate = CALL_IMMEDIATE_BYTE[isa]
    for index in (start, start + size - 1):
        reject(index, "AES expansion instruction bytes differ", validate_entry)
    if isa == "riscv64":
        reject(start + len(text) - 1, "AES expansion fetch suffix differs", validate_entry)
    for index, name in NESTED[isa]:
        reject(start + index + immediate, f"AES expansion {name} call at {index:#x} differs", validate_entry)
    ctr = unique(b"".join(instructions[isa, "ctr"]))
    reject(ctr + CTR[isa] + immediate, "AES CTR reaches a different expansion", validate_entry)
    for name in GCM:
        code, index, _ = gcm_model(root, isa, name)
        reject(unique(code) + index + immediate, f"AES {name} reaches a different expansion", validate_entry)
    bitslice = b"".join(instructions[isa, "bitslice"])
    if isa == "riscv64":
        bitslice += RV_FETCH_SUFFIXES["bitslice"]
    reject(unique(bitslice), f"{target.name}: required AES bitslice mapping or fetch suffix differs", validate_mapping)


def verify(build, root=ROOT, check_mutations=False):
    return check(build, root, mutations=check_mutations, validate_entry=validate,
                 extra_mutations=partial(mutations, root), verify_relinked_entries=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    print(json.dumps(verify(args.build, args.root, args.mutations), indent=2, sort_keys=True))

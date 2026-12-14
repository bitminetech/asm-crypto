#!/usr/bin/env python3
"""Bind AES-128 four-block encryption, its nested calls and its production callers."""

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

# The initial and final transposes surround a ten-round loop.
NESTED = {
    "arm64": ((0x2c, "bitslice"), (0x58, "sbox"), (0x74, "mix"), (0x8c, "bitslice")),
    "x86_64": ((0x1e, "bitslice"), (0x3e, "sbox"), (0x64, "mix"), (0x7c, "bitslice")),
    "riscv64": ((0x2a, "bitslice"), (0x56, "sbox"), (0x76, "mix"), (0x8c, "bitslice")),
}
CTR = {"arm64": 0x84, "x86_64": 0x7d, "riscv64": 0x174}
GCM = {"gcm_ae": "AES128GCMAE", "gcm_ad": "AES128GCMAD"}
MUTATIONS = 157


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
    cipher_site = re.search(r"^def callSites : List Nat := \[\d+, (\d+),", block, re.M)
    require(match is not None and cipher_site is not None, f"{name}: missing instructions or call sites")
    expected = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})", match[1]))
    return expected, int(cipher_site[1]), model_offset(block, "encrypt")


def validate(root, binary, system, isa, nm, instructions):
    model = namespace((root / IMAGE).read_text(), isa)

    def body(name, suffix=b""):
        return profile_text(binary, system, isa, nm, name, sum(map(len, instructions[isa, name])), suffix)

    base, _ = body("ctr")
    xor_entry, ctr = body("ctrXor")
    chunks = instructions[isa, "encrypt4"]
    require(chunks[-1] == RETURN[isa] and chunks.count(RETURN[isa]) == 1, "AES Encrypt4 return differs")
    expected = b"".join(chunks)
    suffix = RV_FETCH_SUFFIXES["encrypt4"] if isa == "riscv64" else b""
    entry, text = body("encrypt4", suffix)
    require(entry - base == model_offset(model, "encrypt4") and entry % 16 == 0, "AES Encrypt4 entry placement differs")
    if isa == "riscv64":
        literal = base + model_offset(model, "literals")
        require(literal % 8 == 2 and (literal + 14) % 8 == (literal + 22) % 8 == 0,
                "AES Encrypt4 RV64 literal or direction placement differs")
    callees = {name: body(name)[0] for name in ("bitslice", "sbox", "mix")}
    for index, name in NESTED[isa]:
        require(call_target(isa, text, index, entry) == callees[name], f"AES Encrypt4 {name} call at {index:#x} differs")
    require(text[:len(expected)] == expected, "AES Encrypt4 instruction bytes differ")
    require(text[len(expected):] == suffix, "AES Encrypt4 fetch suffix differs")
    require(call_target(isa, ctr, CTR[isa], xor_entry) == entry, "AES CTR XOR reaches a different Encrypt4")
    callers = {"ctrXor": {"address": xor_entry, "call_sites": [xor_entry + CTR[isa]], "sha256": sha256(ctr)}}
    for name in GCM:
        ref, index, offset = gcm_model(root, isa, name)
        addr, code = profile_symbol_text(binary, system, isa, nm, name, f"crypto_aes128_{name}", "T", len(ref))
        require(entry - addr == offset and call_target(isa, code, index, addr) == entry,
                f"AES {name} reaches a different Encrypt4")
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
            raise ValueError(f"AES Encrypt4 image mutation at {index} accepted")

    start = unique(text)
    size = sum(map(len, instructions[isa, "encrypt4"]))
    immediate = CALL_IMMEDIATE_BYTE[isa]
    for index in (start, start + size - 1):
        reject(index, "AES Encrypt4 instruction bytes differ", validate_entry)
    if isa == "riscv64":
        reject(start + len(text) - 1, "AES Encrypt4 fetch suffix differs", validate_entry)
    for index, name in NESTED[isa]:
        reject(start + index + immediate, f"AES Encrypt4 {name} call at {index:#x} differs", validate_entry)
    ctr = unique(b"".join(instructions[isa, "ctrXor"]))
    reject(ctr + CTR[isa] + immediate, "AES CTR XOR reaches a different Encrypt4", validate_entry)
    for name in GCM:
        code, index, _ = gcm_model(root, isa, name)
        reject(unique(code) + index + immediate, f"AES {name} reaches a different Encrypt4", validate_entry)
    for name in ("bitslice", "sbox", "mix"):
        child = b"".join(instructions[isa, name])
        if isa == "riscv64":
            child += RV_FETCH_SUFFIXES[name]
        reject(unique(child), f"{target.name}: required AES {name} mapping or fetch suffix differs", validate_mapping)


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

#!/usr/bin/env python3
"""Check X25519's linked entry, callees, and inversion table on all 13 linked profiles."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x25519_invert_linked_images import (
    EXPONENT, TARGETS as INVERT_TARGETS, decode_call, decode_exponent,
    lean_layout as inversion_layout, return_suffix,
)
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "crypto_x25519"
TARGETS = {
    "x86_64": ("X86_64", 62, 0x8664),
    "arm64": ("ARM64", 183, 0xAA64),
    "riscv64": ("RISCV64", 243, None),
}
LEAVES = {
    "cswap": ("cswap", "X25519CswapImage"),
    "add": ("add", "Ed25519AddImage"),
    "sub": ("sub", "Ed25519SubImage"),
    "mul": ("mul", "X25519MulStandardImage"),
    "mulA24": ("mul_a24", "X25519MulA24Image"),
    "invert": ("invert", "X25519InvertImage"),
}
# The standard addition and subtraction proofs pin these continuation parcels.
RV64_LEAF_SUFFIXES = {"add": bytes.fromhex("1300"), "sub": bytes.fromhex("0100")}



def namespace(source, name):
    body = re.search(rf"^namespace {name}\n(.*?)^end {name}$", source, re.M | re.S)
    require(body is not None, f"missing {name} image in Lean")
    return body[1]


def chunks(source, name="instructions"):
    instructions = re.search(rf"^def {name} : List \(Array UInt8\) := \[\n(.*?)^\]$", source, re.M | re.S)
    require(instructions is not None, f"missing Lean instruction list {name}")
    body = re.sub(r"--.*$", "", instructions[1], flags=re.M)
    rows = re.findall(r"#\[([^\]]+)\],?", body)
    require(rows and re.sub(r"#\[[^\]]+\],?", "", body).strip() == "", f"invalid Lean instruction list {name}")
    values = []
    for row in rows:
        fields = [part.strip() for part in row.split(",")]
        require(all(re.fullmatch(r"0x[0-9a-f]{2}", part) for part in fields), f"invalid Lean instruction in {name}")
        values.append(bytes(int(part, 16) for part in fields))
    return values



def direct_call(instruction, isa):
    if isa == "x86_64":
        return len(instruction) == 5 and instruction[0] == 0xE8
    if len(instruction) != 4:
        return False
    word = int.from_bytes(instruction, "little")
    return word >> 26 == 0x25 if isa == "arm64" else word & 0xFFF == 0x0EF

def expected_images(root, isa):
    name = TARGETS[isa][0]
    model_dir = root / "lean/Models"
    model = (model_dir / "X25519LadderImage.lean").read_text()
    function = namespace(model, name)
    instructions = chunks(function)
    calls = re.search(r"^def callSites : List \(Nat × Routine\) := \[\n(.*?)^\]$", function, re.M | re.S)
    offsets = re.search(r"^def routineOffset : Routine → Nat\n((?:  \| .*\n)+)", function, re.M)
    require(calls is not None and offsets is not None, f"missing {name} linked layout")
    called = [(int(off), target) for off, target in re.findall(r"\((\d+), \.(\w+)\),", calls[1])]
    layout = {target: int(off) for target, off in re.findall(r"  \| \.(\w+) => (\d+)\n", offsets[1])}
    require(len(called) == 24 and layout.keys() == LEAVES.keys(), f"invalid {name} linked layout")
    op = {}
    cursor = 0
    for instruction in instructions:
        op[cursor] = instruction
        cursor += len(instruction)
    decoded_calls = [offset for offset, instruction in op.items() if direct_call(instruction, isa)]
    require(decoded_calls == [offset for offset, _ in called], f"{name}: direct calls differ from the Lean layout")
    code = b"".join(instructions)
    for call, target in called:
        require(call in op and decode_call(isa, code, call) == layout[target],
                f"{name}: unexpected direct target at {call:#x}")
    expected = {"entry": (code, return_suffix(model, ENTRY) if isa == "riscv64" else b"")}
    for leaf, (_, model_name) in LEAVES.items():
        text = (model_dir / f"{model_name}.lean").read_text()
        ops = chunks(namespace(text, name))
        suffix = b""
        if isa == "riscv64":
            if leaf in RV64_LEAF_SUFFIXES:
                suffix = RV64_LEAF_SUFFIXES[leaf]
            else:
                suffix = return_suffix(text, leaf)
        expected[leaf] = b"".join(ops), suffix
    return expected, layout, called


def isolated_image(os_name, isa, public, archive, output, macho_linker):
    if os_name == "linux":
        command = ["ld.lld", f"--entry={public}", "-Ttext=0x220000", archive, "-o", output]
    elif os_name == "windows":
        machine = "arm64" if isa == "arm64" else "x64"
        command = ["lld-link", f"/machine:{machine}", f"/entry:{public}", "/subsystem:console",
                   "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{output}", archive]
    else:
        command = [macho_linker, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                   "-no_uuid", "-e", public, "-u", public, "-o", output, archive]
    subprocess.run(command, check=True, capture_output=True)


def linked_routines(path, os_name, isa, elf_machine, pe_machine, nm, names, expected, invert_span):
    if os_name == "linux":
        images = read_images(path, nm, elf_machine, 0, 0, names, extended={})
        for tag, (address, actual) in images.items():
            code, suffix = expected[tag]
            require(actual == code, f"{path}: {names[tag][0]} symbol differs from Lean")
            span = invert_span if tag == "invert" else len(code) + len(suffix)
            if span > len(code):
                images[tag] = address, elf_executable_bytes(path, address, span)
        return images
    images = {}
    for tag, (symbol, kind) in names.items():
        size = invert_span if tag == "invert" else len(expected[tag][0])
        if os_name == "macos":
            exported = f"_{symbol}" if tag == "entry" else symbol
            images[tag] = symbol_bytes_macho(path, isa, size, nm, exported, symbol_kind=kind)
        else:
            images[tag] = symbol_bytes_pe(path, pe_machine, size, nm, symbol, symbol_kind=kind)
    return images


def verify_image(path, isa, names, images, expected, layout, calls, exp_offset, inv_calls):
    entry, _ = images["entry"]
    verified = {}
    for tag, (address, loaded) in images.items():
        code, suffix = expected[tag]
        actual = loaded[:len(code) + len(suffix)] if tag == "invert" else loaded
        require(actual == code + suffix, f"{path}: {names[tag][0]} differs from Lean")
        if tag != "entry":
            require(address == entry + layout[tag], f"{path}: {names[tag][0]} offset differs")
        require(isa != "riscv64" or address % 8 == 0, f"{path}: {names[tag][0]} alignment differs")
        verified[names[tag][0]] = {"entry_address": address, "instruction_sha256": sha256(code),
                                  "fetch_suffix": suffix.hex()}
    _, entry_image = images["entry"]
    require(all(entry + decode_call(isa, entry_image, site) == images[tag][0] for site, tag in calls),
            f"{path}: ladder calls differ from Lean")
    inv_entry, inv_image = images["invert"]
    exponent_site = INVERT_TARGETS[isa][3]
    require(inv_image[exp_offset:] == EXPONENT and decode_exponent(isa, inv_image, exponent_site) == exp_offset,
            f"{path}: inversion exponent table differs from Lean")
    require(all(inv_entry + decode_call(isa, inv_image, site) == images["mul"][0] for site in inv_calls),
            f"{path}: inversion does not call the verified multiplier")
    return {"sha256": sha256(path.read_bytes()), "routines": verified}


def check(build, nm="llvm-nm", linker="ld64.lld", root=ROOT):
    report = {}
    names = {"entry": (ENTRY, "T"), **{
        tag: (f"{ENTRY}_{symbol}", "t") for tag, (symbol, _) in LEAVES.items()
    }}
    inversion = (root / "lean/Models/X25519InvertImage.lean").read_text()
    with TemporaryDirectory() as probe:
        for isa, (name, elf_machine, pe_machine) in TARGETS.items():
            expected, layout, calls = expected_images(root, isa)
            _, mul_offset, exp_offset, inv_calls = inversion_layout(inversion, name, len(expected["invert"][0]))
            require(layout["invert"] + mul_offset == layout["mul"], f"{isa}: nested multiplier moved")
            invert_span = exp_offset + len(EXPONENT)
            os_names = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name in os_names:
                directory = build / f"{os_name}-{isa}"
                member = (directory / "x25519.o").read_bytes()
                public = f"_{ENTRY}" if os_name == "macos" else ENTRY
                for variant in variants:
                    target = directory.name + variant
                    archive_path = directory / f"libasm-crypto{variant}.a"
                    archive = archive_path.read_bytes()
                    binding = archive_binding(os_name, archive, member, public.encode(), member_name="x25519.o")
                    relink = Path(probe) / target
                    isolated_image(os_name, isa, public, archive_path, relink, linker)
                    binaries = {"relink": relink}
                    if os_name != "macos":
                        binary = directory / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                        binaries["runner"] = binary
                    images = {}
                    for role, binary in binaries.items():
                        routines = linked_routines(binary, os_name, isa, elf_machine, pe_machine, nm, names,
                                                   expected, invert_span)
                        images[role] = verify_image(binary, isa, names, routines, expected, layout, calls,
                                                    exp_offset, inv_calls)
                    report[target] = {
                        "archive_sha256": sha256(archive), "archive_entry": binding,
                        "object_sha256": sha256(member), "images": images,
                        "calls": [[offset, routine] for offset, routine in calls],
                        "inversion_exponent_offset": exp_offset, "inversion_exponent_hex": EXPONENT.hex(),
                        "inversion_multiply_calls": list(inv_calls),
                    }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, linker=args.linker, root=args.root), indent=2, sort_keys=True))

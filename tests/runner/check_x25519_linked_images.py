#!/usr/bin/env python3
"""Check X25519's linked entry, callees, and inversion table on all seven targets."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import archive_object, require
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_x25519_invert_linked_images import (
    EXPONENT, decode_call, decode_exponent, lean_layout as inversion_layout, return_suffix,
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
    "add": ("add", "X25519AddImage"),
    "sub": ("sub", "Curve25519SubImage"),
    "mul": ("mul", "X25519MulImage"),
    "mulA24": ("mul_a24", "X25519MulA24Image"),
    "invert": ("invert", "X25519InvertImage"),
}
ADD_NAMES = {"X86_64": "x86Instructions", "ARM64": "arm64Instructions", "RISCV64": "riscvInstructions"}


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
        ops = chunks(text, ADD_NAMES[name]) if leaf == "add" else chunks(namespace(text, name))
        suffix = b""
        if isa == "riscv64":
            if leaf == "sub":
                declaration = (root / "lean/Proofs/Curve25519Sub/RISCV64Equal.lean").read_text()
                options = re.findall(r"^  \| \.x25519 => 0x([0-9a-f]{4})$", declaration, re.M)
                require(len(options) == 1, "missing X25519 subtraction fetch suffix")
                suffix = int(options[0], 16).to_bytes(2, "little")
            elif leaf in {"add", "cswap"}:
                # The checked decoder uses the low halfword for these returns.
                # Check the extra bytes are mapped and record their actual values.
                suffix = None
            else:
                suffix = return_suffix(text, leaf)
        expected[leaf] = b"".join(ops), suffix
    return expected, layout, called


def check(build, nm="llvm-nm", linker="ld64.lld", root=ROOT):
    report = {}
    names = {"entry": (ENTRY, "T"), **{
        leaf: (f"{ENTRY}_{suffix}", "t") for leaf, (suffix, _) in LEAVES.items()
    }}
    model_dir = root / "lean/Models"
    inversion = (model_dir / "X25519InvertImage.lean").read_text()
    with TemporaryDirectory() as probe:
        for isa, (name, elf_machine, pe_machine) in TARGETS.items():
            expected, layout, calls = expected_images(root, isa)
            _, mul_offset, exp_offset, inv_calls = inversion_layout(inversion, name, len(expected["invert"][0]))
            require(layout["invert"] + mul_offset == layout["mul"], f"{isa}: nested multiplier moved")
            span = exp_offset + len(EXPONENT)
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                archive_path = directory / "libasm-crypto.a"
                archive = archive_path.read_bytes()
                member = (directory / "x25519.o").read_bytes()
                require(archive_object(archive, "x25519.o") == member, f"{target}: mismatched archive member")
                public = f"_{ENTRY}" if os_name == "macos" else ENTRY
                binding = archive_binding(os_name, archive, member, public.encode(), member_name="x25519.o")
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "linux":
                    extents = {key: (len(code), len(code) + 2) for key, (code, suffix) in expected.items() if suffix != b""}
                    extents["invert"] = len(expected["invert"][0]), span
                    images = read_images(binary, nm, elf_machine, 0, 0, names, extended=extents)
                else:
                    if os_name == "macos" and not binary.is_file():
                        binary = Path(probe) / target
                        static = [] if Path(linker).name == "ld64.lld" else ["-static"]
                        subprocess.run([linker, "-arch", isa, *static, "-platform_version", "macos", "12.0", "12.0",
                                        "-no_uuid", "-e", public, "-u", public, "-o", binary, archive_path],
                                       check=True, capture_output=True)
                    images = {}
                    for key, (symbol, kind) in names.items():
                        size = span if key == "invert" else len(expected[key][0])
                        if os_name == "macos":
                            native = public if key == "entry" else symbol
                            images[key] = symbol_bytes_macho(binary, isa, size, nm, native, symbol_kind=kind)
                        else:
                            images[key] = symbol_bytes_pe(binary, pe_machine, size, nm, symbol, symbol_kind=kind)
                entry = images["entry"][0]
                verified = {}
                for key, (address, loaded) in images.items():
                    code, suffix = expected[key]
                    width = len(code) + (2 if suffix != b"" else 0)
                    actual = loaded[:width] if key == "invert" else loaded
                    continuation = actual[len(code):]
                    require(len(actual) == width and actual[:len(code)] == code and
                            (suffix is None or continuation == suffix), f"{target}: {names[key][0]} differs from Lean")
                    if key != "entry":
                        require(address == entry + layout[key], f"{target}: {names[key][0]} is at the wrong displacement")
                    verified[names[key][0]] = {"entry_address": address,
                                                 "instruction_sha256": sha256(code), "fetch_suffix": continuation.hex()}
                inv_entry, inv_image = images["invert"]
                require(inv_image[exp_offset:] == EXPONENT and decode_exponent(isa, inv_image, {"X86_64": 0x78, "ARM64": 0x54, "RISCV64": 0x54}[name]) == exp_offset,
                        f"{target}: inversion exponent table differs from Lean")
                require(all(inv_entry + decode_call(isa, inv_image, site) == images["mul"][0] for site in inv_calls),
                        f"{target}: inversion does not call the proved multiplier")
                report[target] = {
                    "archive_sha256": sha256(archive),
                    "linked_artifact_sha256": sha256(binary.read_bytes()),
                    "routines": {ENTRY: {
                        **verified[ENTRY], "archive_entry": binding, "object_sha256": sha256(member),
                        "callee_images": {key: d for key, d in verified.items() if key != ENTRY},
                        "calls": calls,
                        "exponent_offset": exp_offset, "exponent_hex": EXPONENT.hex(),
                    }},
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

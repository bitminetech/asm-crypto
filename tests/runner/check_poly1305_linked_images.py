#!/usr/bin/env python3
"""Record the linked instruction images for Poly1305 and ChaCha20-Poly1305."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, chunk, require
from check_chacha20_linked_images import OBJECTS, check as check_chacha20, sha256
from check_hmac_linked_images import read_images
from check_keccak_linked_images import instruction_chunks
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/Poly1305Image.lean"
ROUTINES = {
    "encrypt": ("crypto_chacha20_aead_encrypt", "T"),
    "decrypt": ("crypto_chacha20_aead_decrypt", "T"),
    "mac": ("crypto_poly1305_mac", "T"),
    "init": ("crypto_poly1305_init", "t"),
    "blocks": ("crypto_poly1305_blocks", "t"),
    "emit": ("crypto_poly1305_emit", "t"),
}
CALLEES = {"block": "crypto_chacha20_block", "xor": "crypto_chacha20_xor"}
BLOCK_OFFSETS = {"arm64": 0x2E0, "x86_64": 0x300, "riscv64": 0x230}
TARGETS = {
    "arm64": ("ARM64", 183, (0x158, 0x174, 0xE4, 0x50, 0xE0, 0x38)),
    "x86_64": ("X86_64", 62, (0x169, 0x188, 0xD0, 0x5A, 0x114, 0x3F)),
    "riscv64": ("RISCV64", 243, (0x104, 0x11A, 0xB4, 0x16C, 0xE4, 0x58)),
}


def linked_images(build, nm):
    images = {}
    for isa, (_, machine, sizes) in TARGETS.items():
        runner = build / f"linux-{isa}" / "runner"
        images[isa] = read_images(runner, nm, machine, 0, 0, ROUTINES,
                                  extended={key: (size, size) for key, size in zip(ROUTINES, sizes)})
    return images


def render(images, instructions):
    lines = ["import Init.Data.BitVec.Basic\n", "namespace Crypto.Poly1305\n"]
    for isa, (namespace, _, _) in TARGETS.items():
        image = images[isa]
        base = image["encrypt"][0]
        lines.append(f"namespace {namespace}\n")
        for key, (address, data) in image.items():
            rows = [", ".join(f"0x{byte:02x}" for byte in item) for item in instructions[isa, key]]
            lines.extend([
                f"def {key}Offset : Nat := 0x{address - base:x}",
                f"def {key}Size : Nat := 0x{len(data):x}",
                f"def {key}Instructions : List (Array UInt8) := [\n  #[" + "],\n  #[".join(rows) + "]\n]\n",
            ])
        lines.append(f"end {namespace}\n")
    lines.append("end Crypto.Poly1305\n")
    return "\n".join(lines)


def recorded_chunks(source):
    result = {}
    row = r"  #\[0x[0-9a-f]{2}(?:, 0x[0-9a-f]{2})*\]"
    for isa, (namespace, _, _) in TARGETS.items():
        section = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
        require(section is not None, f"missing Poly1305 namespace {namespace}")
        for key in ROUTINES:
            marker = rf"^def {key}Instructions : List \(Array UInt8\) := \[\n"
            code = re.search(marker + r"(" + row + r"(?:,\n" + row + r")*)\n\]$", section[1], re.M)
            require(code is not None, f"invalid instruction array for {isa} {key}")
            result[isa, key] = [bytes.fromhex("".join(re.findall(r"0x([0-9a-f]{2})", line)))
                                for line in code[1].splitlines()]
    return result


def resolve_text(target, obj_path, obj, text_offset, nm, objdump):
    """Apply the text relocations of the pinned COFF and Mach-O objects."""
    names = tuple(name for name, _ in ROUTINES.values()) + tuple(CALLEES.values())
    symbols = {}
    for line in subprocess.check_output([nm, "-n", obj_path], text=True).splitlines():
        match = re.fullmatch(r"([0-9a-f]+) ([Tt]) (_?crypto_\w+)", line)
        if match and match[3].removeprefix("_") in names:
            name = match[3].removeprefix("_")
            require(name not in symbols, f"{target}: duplicate symbol {name}")
            symbols[name] = int(match[1], 16)
    require(set(symbols) == set(names), f"{target}: missing routine symbols")
    require(symbols[ROUTINES["encrypt"][0]] == 0, f"{target}: incorrect text base")
    text = bytearray(obj[text_offset:])
    section = ""
    for line in subprocess.check_output([objdump, "-r", obj_path], text=True).splitlines():
        title = re.fullmatch(r"RELOCATION RECORDS FOR \[(\w*\.?\w+)\]:", line)
        if title:
            section = title[1]
            continue
        if section not in (".text", "__text") or not line or line.startswith("OFFSET"):
            continue
        match = re.fullmatch(r"([0-9a-f]+)\s+(\w+)\s+(_?crypto_\w+)", line)
        require(match is not None, f"{target}: unsupported text relocation: {line}")
        offset, kind, name = int(match[1], 16), match[2], match[3].removeprefix("_")
        require(name in symbols, f"{target}: relocation target {name} is outside the linked routines")
        if kind == "IMAGE_REL_ARM64_BRANCH26":
            (word,) = struct.unpack_from("<I", text, offset)
            delta = symbols[name] - offset
            require(word == 0x94000000 and delta % 4 == 0 and -(1 << 27) <= delta < (1 << 27),
                    f"{target}: invalid BL relocation")
            struct.pack_into("<I", text, offset, word | ((delta // 4) & ((1 << 26) - 1)))
        elif kind in ("IMAGE_REL_AMD64_REL32", "X86_64_RELOC_BRANCH", "X86_64_RELOC_SIGNED"):
            (addend,) = struct.unpack_from("<i", text, offset)
            struct.pack_into("<i", text, offset, symbols[name] + addend - (offset + 4))
        else:
            raise ValueError(f"{target}: unexpected text relocation {kind}")
    return text, symbols


def check(build, nm, root, objdump="llvm-objdump"):
    linked = linked_images(build, nm)
    chacha = check_chacha20(build, nm, root)
    source = (root / IMAGE).read_text()
    instructions = recorded_chunks(source)
    require(source == render(linked, instructions), "linked Poly1305 layout differs from Lean")
    for (isa, key), chunks in instructions.items():
        require(b"".join(chunks) == linked[isa][key][1], f"{isa} {key}: instruction bytes differ")

    report = {}
    for target, (text_offset, identity) in OBJECTS.items():
        os_name, isa = target.split("-", 1)
        directory = build / target
        obj_path = directory / "chacha20.o"
        obj = obj_path.read_bytes()
        archive = (directory / "libasm-crypto.a").read_bytes()
        require(sha256(obj) == identity, f"{target}: unexpected ChaCha20 object")
        require(archive_object(archive, "chacha20.o") == obj, f"{target}: archive and object differ")
        prefix = "_" if os_name == "macos" else ""
        entries = {name: archive_binding(os_name, archive, obj, (prefix + name).encode(), "chacha20.o")
                   for name, kind in ROUTINES.values() if kind == "T"}
        image = linked[isa]
        base = image["encrypt"][0]
        dependencies = chacha[target]
        block_offset = BLOCK_OFFSETS[isa]
        if os_name == "linux":
            require(dependencies["entry_address"] == base + block_offset, f"{target}: ChaCha20 entry differs")
        if isa != "riscv64":
            text, symbols = resolve_text(target, obj_path, obj, text_offset, nm, objdump)
            for routine, name in CALLEES.items():
                record = dependencies["routines"][routine]
                require(symbols[name] == block_offset + record["offset"], f"{target}: symbol position differs for {name}")
            for key, (address, data) in image.items():
                name = ROUTINES[key][0]
                require(symbols[name] == address - base, f"{target}: symbol position differs for {name}")
                require(chunk(text, symbols[name], len(data)) == data, f"{target}: linked {name} differs")
        report[target] = {
            "archive_sha256": sha256(archive),
            "object_sha256": identity,
            "archive_entries": entries,
            "chacha20_dependencies": {
                routine: {**record, "offset": block_offset + record["offset"]}
                for routine, record in dependencies["routines"].items()
            },
            "routines": {key: {"offset": address - base, "bytes": len(data), "sha256": sha256(data)}
                         for key, (address, data) in image.items()},
        }
        if os_name == "linux":
            report[target].update(entry_address=base, runner_sha256=sha256((directory / "runner").read_bytes()))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        images = linked_images(args.build, args.nm)
        instructions = {
            (isa, key): instruction_chunks(isa, args.build / f"linux-{isa}" / "runner", address, data, args.objdump)
            for isa, routines in images.items() for key, (address, data) in routines.items()
        }
        print(render(images, instructions), end="")
    else:
        print(json.dumps(check(args.build, args.nm, ROOT, args.objdump), indent=2))

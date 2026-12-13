#!/usr/bin/env python3
"""Bind the two object-local ChaCha20 routines to their checked instruction bytes."""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, chunk, require
from check_hmac_linked_images import read_images
from check_keccak_linked_images import instruction_chunks, lean_array
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/ChaCha20Image.lean"
ROUTINES = {
    "block": ("crypto_chacha20_block", "t"),
    "xor": ("crypto_chacha20_xor", "t"),
}
TARGETS = {
    "arm64": ("ARM64", 183, 0x2A8, 0xD0),
    "x86_64": ("X86_64", 62, 0x17F, 0x93),
    "riscv64": ("RISCV64", 243, 0x3C8, 0xAA),
}
CONSTANTS_OFFSET = 0x480  # From the x86-64 block entry to the 16-byte constant.
# Whole-object pins include text and metadata relocation records. The RV64
# instruction bytes below come from the fully relaxed linked ELF.
OBJECTS = {
    "linux-arm64": (0x40, "b207da106367e41878d11760f03d96690058b3f767d78b494b6d1339f515f103"),
    "linux-x86_64": (0x40, "7f912cf9b6a90181914448f7d89d67a886709e8d73d04c89b9939c2e1ab835fc"),
    "linux-riscv64": (0x40, "e136340c1692e693a24b1c060c67ebd5444c77d6cda435b80ce0ba41a8169dc6"),
    "windows-arm64": (0xDC, "f40b3b08a1552854deb337c7b22f02d3707df727c83cc500a6812453158fb983"),
    "windows-x86_64": (0xDC, "b251a77d67ff6cae52d5efee839a5e6160c20be42bb360415220f50798b3cfaa"),
    "macos-arm64": (472, "90958918b6bfd0d58285a9dd77e20e2e267e3dc84e708be4c3cbe0768b76e428"),
    "macos-x86_64": (472, "b2727db1fcb20a29044f016d6fb301ca2d26ab5445d355a5eafbfb5f2496fa0d"),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def linked_images(build, nm):
    images = {}
    for isa, (_, machine, block_size, xor_size) in TARGETS.items():
        block_extent = CONSTANTS_OFFSET + 16 if isa == "x86_64" else block_size
        result = read_images(build / f"linux-{isa}" / "runner", nm, machine, 0, 0, ROUTINES,
                             extended={"block": (block_size, block_extent), "xor": (xor_size, xor_size)})
        base, block = result["block"]
        result["block"] = (base, block[:block_size])
        if isa == "x86_64":
            result["constants"] = (base + CONSTANTS_OFFSET, block[CONSTANTS_OFFSET:])
        images[isa] = result
    return images


def render_image(images, chunks):
    parts = ["import Init.Data.BitVec.Basic\n", "namespace Crypto.ChaCha20\n"]
    for isa, (namespace, _, _, _) in TARGETS.items():
        image = images[isa]
        base = image["block"][0]
        parts.append(f"namespace {namespace}\n")
        for routine in ROUTINES:
            address, code = image[routine]
            rows = [", ".join(f"0x{byte:02x}" for byte in instruction) for instruction in chunks[isa, routine]]
            parts.append(f"def {routine}Offset : Nat := 0x{address - base:x}")
            parts.append(f"def {routine}Size : Nat := 0x{len(code):x}")
            parts.append(f"def {routine}Instructions : List (Array UInt8) := [\n  #[" +
                         "],\n  #[".join(rows) + "]\n]\n")
        if "constants" in image:
            address, constants = image["constants"]
            parts.append(f"def constantsOffset : Nat := 0x{address - base:x}")
            parts.append("def constants : Array UInt8 := " + lean_array(constants) + "\n")
        parts.append(f"end {namespace}\n")
    parts.append("end Crypto.ChaCha20\n")
    return "\n".join(parts)


def recorded_chunks(source):
    chunks = {}
    row = r"  #\[0x[0-9a-f]{2}(?:, 0x[0-9a-f]{2})*\]"
    for isa, (namespace, _, _, _) in TARGETS.items():
        section = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
        require(section is not None, f"missing ChaCha20 namespace {namespace}")
        for routine in ROUTINES:
            pattern = rf"^def {routine}Instructions : List \(Array UInt8\) := \[\n"
            match = re.search(pattern + r"(" + row + r"(?:,\n" + row + r")*)\n\]$", section[1], re.M)
            require(match is not None, f"invalid ChaCha20 instruction array for {isa} {routine}")
            chunks[isa, routine] = [bytes.fromhex("".join(re.findall(r"0x([0-9a-f]{2})", line)))
                                    for line in match[1].splitlines()]
    return chunks


def check(build, nm, root):
    linked = linked_images(build, nm)
    source = (root / IMAGE).read_text()
    chunks = recorded_chunks(source)
    require(render_image(linked, chunks) == source, "linked ChaCha20 layout differs from the Lean image")
    for (isa, routine), instructions in chunks.items():
        require(b"".join(instructions) == linked[isa][routine][1],
                f"{isa} {routine}: linked instruction bytes differ from Lean")

    records = {}
    for target, (text_offset, identity) in OBJECTS.items():
        os, isa = target.split("-", 1)
        directory = build / target
        obj = (directory / "chacha20.o").read_bytes()
        archive = (directory / "libasm-crypto.a").read_bytes()
        require(sha256(obj) == identity, f"{target}: unexpected ChaCha20 object")
        require(archive_object(archive, "chacha20.o") == obj, f"{target}: archive and object differ")
        anchor = ("_" if os == "macos" else "") + "crypto_chacha20_aead_encrypt"
        member = archive_binding(os, archive, obj, anchor.encode(), "chacha20.o")
        image = linked[isa]
        base = image["block"][0]
        if isa != "riscv64":
            # Use the same relocation checks as the enclosing AEAD binder.
            from check_poly1305_linked_images import resolve_text
            linked_text, symbols = resolve_text(target, directory / "chacha20.o", obj, text_offset, nm, "llvm-objdump")
            entry = symbols[ROUTINES["block"][0]]
            for name, (address, data) in image.items():
                offset = entry + address - base
                require(chunk(linked_text, offset, len(data)) == data,
                        f"{target}: relocated {name} differs from the Lean image")
        records[target] = {
            "archive_member_offset": member,
            "archive_sha256": sha256(archive),
            "object_sha256": identity,
            "routines": {name: {"offset": address - base, "bytes": len(data), "sha256": sha256(data)}
                         for name, (address, data) in image.items()},
        }
        if os == "linux":
            records[target].update(entry_address=base, runner_sha256=sha256((directory / "runner").read_bytes()))
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        linked = linked_images(args.build, args.nm)
        chunks = {}
        for isa, routines in linked.items():
            for name in ROUTINES:
                address, code = routines[name]
                chunks[isa, name] = instruction_chunks(isa, args.build / f"linux-{isa}" / "runner",
                                                        address, code, args.objdump)
        print(render_image(linked, chunks), end="")
    else:
        print(json.dumps(check(args.build, args.nm, ROOT), indent=2))

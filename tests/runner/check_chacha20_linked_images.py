#!/usr/bin/env python3
"""Bind the two object-local ChaCha20 routines to their checked instruction bytes."""
import argparse
import hashlib
import json
import re
import struct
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
    "arm64": ("ARM64", 183, 0x2A0, 0xCC),
    "x86_64": ("X86_64", 62, 0x17F, 0x8C),
    "riscv64": ("RISCV64", 243, 0x3C0, 0xA8),
}
CONSTANTS_OFFSET = 0x480  # From the x86-64 block entry to the 16-byte constant.
# Whole-object pins include text and metadata relocation records. The RV64
# instruction bytes below come from the fully relaxed linked ELF.
OBJECTS = {
    "linux-arm64": (0x40, "8f3b6653a3e60724262a9532a97905e0046a8ca134d820b56810b10acb54aa8f"),
    "linux-x86_64": (0x40, "333e06a5b3721352666b8888278c0b6d33361c136144bad2c231b35f5151da82"),
    "linux-riscv64": (0x40, "fdb2c27aed461a05ea0aedbcb0bceabeb86bf45c6eb1417044518153e64a22d8"),
    "windows-arm64": (0xDC, "a33d256c0d2e3ed53f732a95579c28c5c49934b4e4f4428ed362c33755499fd4"),
    "windows-x86_64": (0xDC, "1e798426b231549a56fb1f57cd65f5c684429620e325089c12c834654e71181a"),
    "macos-arm64": (472, "1a2ca7207d5550c97db4f4b974812abca31da296cb2746ec7d7e3cd3464f9080"),
    "macos-x86_64": (472, "0765b7de000b70a502185f6cde6e7a9ac1e73cd524dac72ccee6906f106741c2"),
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


def resolved_object_text(target, obj, text_offset):
    text = bytearray(obj[text_offset:])

    def rel32(site, symbol):
        addend, = struct.unpack_from("<i", text, site)
        struct.pack_into("<i", text, site, symbol + addend - (site + 4))

    if target == "windows-arm64":
        # IMAGE_REL_ARM64_BRANCH26 from xor's BL to the local block symbol.
        site, symbol = 0x5CC, 0x2E0
        instruction, = struct.unpack_from("<I", text, site)
        require(instruction == 0x94000000, "unexpected ARM64 BL addend")
        displacement = (symbol - site) // 4
        struct.pack_into("<I", text, site, instruction | (displacement & ((1 << 26) - 1)))
    if target in ("windows-x86_64", "macos-x86_64"):
        rel32(0x4B2, 0x300)
    if target == "macos-x86_64":
        # X86_64_RELOC_SIGNED uses the local Poly1305 blocks symbol plus 0x140.
        # Both references land at the unchanged 16-byte ChaCha20 constant.
        rel32(0x304, 0x640)
        rel32(0x42F, 0x640)
    return text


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
            linked_text = resolved_object_text(target, obj, text_offset)
            entry = 0x2E0 if isa == "arm64" else 0x300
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

#!/usr/bin/env python3
"""Bind the Keccak-256 proof image, including the round constants, to the builds."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import chunk, require
from check_hmac_linked_images import read_images
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/Keccak256Image.lean"
SYMBOL = "crypto_keccak256"
TARGETS = {
    "arm64": ("ARM64", 183, 0x5BC),
    "x86_64": ("X86_64", 62, 0x700),
    "riscv64": ("RISCV64", 243, 0x55A),
}

# The inspected ELF, COFF and Mach-O objects fix symbol placement and the
# metadata relocations. Only the RV64 object has text relocations. Its final
# instructions after relaxation are checked in the static ELF runner below.
OBJECTS = {
    "linux-arm64": (64, "83fb57f82a21545c0e9c077a6b987f166c74da129e3d45f54ec57d519d4bf6ed"),
    "windows-arm64": (220, "ae3602d094e15874284d80137facffdc262262a394559ee68aab6a9b840a3a30"),
    "macos-arm64": (472, "39a7ec2825dc1de30c5cb461d2677b896c668ab337f889de9d3f50dd746b73b3"),
    "linux-x86_64": (64, "83d0f0eb996e95f6a8e1535c9bac4235edd78cf50ef7ecc4c9a6d134babcc9af"),
    "windows-x86_64": (220, "41935fa5f6fdf531fea180ae20ed7c12579eef519ebe6fa3ae25a12f503453f7"),
    "macos-x86_64": (472, "f5c56bb91a751125b2c4a0b5d4262b0aa087c9dc0b1a28d45b03ed066a27ac1e"),
    "linux-riscv64": (64, "5fb71f03e5227fb16783251e44349ba3a5692c964045db918ea3881d580e2dd6"),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def table_offset(code_bytes):
    return (code_bytes + 7) & ~7


def linked_images(build, nm):
    linked = {}
    for isa, (_, machine, code_bytes) in TARGETS.items():
        runner = build / f"linux-{isa}" / "runner"
        bounds = {"keccak": (code_bytes, table_offset(code_bytes) + 8 * 24)}
        image = read_images(runner, nm, machine, 0, 0, {"keccak": (SYMBOL, "T")}, extended=bounds)
        linked[isa] = image["keccak"]
    return linked


def instruction_chunks(isa, executable, address, code, objdump):
    """Use disassembly only to propose boundaries. Lean checks each decode."""
    result = subprocess.check_output(
        [objdump, "-d", f"--start-address={address}", f"--stop-address={address + len(code)}", executable],
        text=True,
    )
    chunks = []
    cursor = address
    encoding = r"(?:[0-9a-f]{2}\s+)+" if isa == "x86_64" else r"(?:[0-9a-f]{8}|[0-9a-f]{4})(?=\s)"
    for line in result.splitlines():
        match = re.match(r"^\s*([0-9a-f]+):\s+(" + encoding + ")", line)
        if match:
            require(int(match[1], 16) == cursor, "noncontiguous Keccak instruction boundary")
            instruction = bytes.fromhex(match[2])
            if isa != "x86_64":
                instruction = instruction[::-1]
            chunks.append(instruction)
            cursor += len(instruction)
    require(b"".join(chunks) == code, "disassembly bytes differ from linked Keccak code")
    return chunks


def lean_array(data):
    rows = [", ".join(f"0x{byte:02x}" for byte in data[i:i + 16]) for i in range(0, len(data), 16)]
    return "#[\n  " + ",\n  ".join(rows) + "\n]" if rows else "#[]"


def render_image(images, chunks):
    lines = ["import Init.Data.BitVec.Basic\n", "namespace Crypto.Keccak256\n"]
    for isa, (namespace, _, code_bytes) in TARGETS.items():
        _, image = images[isa]
        constants = table_offset(code_bytes)
        lines.extend([f"namespace {namespace}\n", f"def codeBytes : Nat := 0x{code_bytes:x}",
                      f"def constantsOffset : Nat := 0x{constants:x}\n"])
        rows = [", ".join(f"0x{byte:02x}" for byte in instruction) for instruction in chunks[isa]]
        lines.append("def instructions : List (Array UInt8) := [\n  #[" + "],\n  #[".join(rows) + "]\n]")
        lines.append("def code : Array UInt8 := (instructions.flatMap Array.toList).toArray")
        for name, data in (("padding", image[code_bytes:constants]), ("constants", image[constants:])):
            lines.append(f"def {name} : Array UInt8 := {lean_array(data)}")
        lines.extend(["\ndef image : Array UInt8 := code ++ padding ++ constants\n", f"end {namespace}\n"])
    lines.append("end Crypto.Keccak256\n")
    return "\n".join(lines)


def recorded_chunks(source):
    """Read the canonical generated instruction arrays. Lean checks their boundaries."""
    chunks = {}
    byte_array = r"  #\[0x[0-9a-f]{2}(?:, 0x[0-9a-f]{2})*\]"
    for isa, (namespace, _, _) in TARGETS.items():
        region = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
        require(region is not None, f"{isa}: missing Lean image namespace")
        match = re.search(r"^def instructions : List \(Array UInt8\) := \[\n(" + byte_array
                          + r"(?:,\n" + byte_array + r")*)\n\]$", region[1], re.M)
        require(match is not None, f"{isa}: invalid Lean instruction array")
        chunks[isa] = [bytes(int(byte, 16) for byte in re.findall(r"0x([0-9a-f]{2})", row))
                       for row in match[1].splitlines()]
    return chunks


def region(path, os, isa, size, nm):
    if os == "linux":
        _, machine, width = TARGETS[isa]
        return read_images(path, nm, machine, 0, 0, {"keccak": (SYMBOL, "T")},
                           extended={"keccak": (width, size)})["keccak"]

    from check_x25519_add_linked_images import macho_code_at, pe_code_at
    symbol = ("_" if os == "macos" else "") + SYMBOL
    found = [int(fields[0], 16)
             for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()
             if len(fields := row.split()) == 3 and fields[1:] == ["T", symbol]]
    require(len(found) == 1, f"{path}: expected one global text symbol {symbol}")
    reader = macho_code_at if os == "macos" else pe_code_at
    return found[0], reader(path, isa, found[0], size, leaf=SYMBOL)


def check(build, nm, root, *, lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    from check_bls_fp6_neg_linked_images import relink
    linked = linked_images(build, nm)
    source = (root / IMAGE).read_text()
    chunks = recorded_chunks(source)
    for isa, (_, _, code_length) in TARGETS.items():
        require(b"".join(chunks[isa]) == linked[isa][1][:code_length], f"{isa}: linked instructions differ from Lean")
    require(render_image(linked, chunks) == source, "linked Keccak images differ from Lean")
    records = {}
    with TemporaryDirectory() as temp:
        for target, (offset, identity) in OBJECTS.items():
            os, isa = target.split("-", 1)
            directory = build / target
            obj = (directory / "keccak.o").read_bytes()
            require(sha256(obj) == identity, f"{target}: unexpected Keccak object")
            symbol = ("_" if os == "macos" else "") + SYMBOL
            image = linked[isa][1]
            if isa != "riscv64":
                require(chunk(obj, offset, len(image)) == image, f"{target}: Keccak instructions or constants differ")
            for suffix in ("", "-sha") if isa != "riscv64" else ("",):
                profile = target + suffix
                archive_path = directory / f"libasm-crypto{suffix}.a"
                archive = archive_path.read_bytes()
                member_offset = archive_binding(os, archive, obj, symbol.encode(), "keccak.o")
                probe = Path(temp) / profile
                relink(isa, os, archive_path, probe, symbol, lld, lld_link, ld64)
                address, raw = region(probe, os, isa, len(image), nm)
                require(raw == image, f"{profile}: relinked instructions or constants differ")
                record = {
                    "symbol": symbol, "archive_member_offset": member_offset, "entry_offset": 0,
                    "object_sha256": identity, "archive_sha256": sha256(archive),
                    "relink_sha256": sha256(probe.read_bytes()), "relink_entry": address,
                    "code_bytes": TARGETS[isa][2], "image_bytes": len(image), "image_sha256": sha256(image),
                }
                if os != "macos":
                    extension = ".exe" if os == "windows" else ""
                    runner = directory / f"runner{suffix}{extension}"
                    address, raw = region(runner, os, isa, len(image), nm)
                    require(raw == image, f"{profile}: runner instructions or constants differ")
                    record.update(entry_address=address, runner_sha256=sha256(runner.read_bytes()))
                records[profile] = record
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
        chunks = {isa: instruction_chunks(isa, args.build / f"linux-{isa}" / "runner", linked[isa][0],
                                         linked[isa][1][:code_length], args.objdump)
                  for isa, (_, _, code_length) in TARGETS.items()}
        print(render_image(linked, chunks), end="")
    else:
        print(json.dumps(check(args.build, args.nm, ROOT), indent=2))

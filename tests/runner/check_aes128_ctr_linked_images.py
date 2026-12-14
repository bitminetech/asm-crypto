#!/usr/bin/env python3
"""Bind the AES-128 CTR call graph and its literals to the built artifacts."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, chunk, require
from check_hmac_linked_images import read_images
from check_keccak_linked_images import instruction_chunks, lean_array, sha256
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/AES128CTRImage.lean"
ROUTINES = {
    "ctr": ("crypto_aes128_ctr", "T"),
    "expand": ("crypto_aes128_expand", "t"),
    "ctrXor": ("crypto_aes128_ctr_xor", "t"),
    "encrypt4": ("crypto_aes128_encrypt4", "t"),
    "bitslice": ("crypto_aes128_bitslice", "t"),
    "sbox": ("crypto_aes128_sbox", "t"),
    "mix": ("crypto_aes128_mix", "t"),
}
LITERAL_ANCHOR = ("crypto_aes128_ghash", "t")
# The verified routines use data at the end of the AES text section. The
# adjacent GHASH symbol locates that data in an ELF without local labels.
TARGETS = {
    "arm64": ("ARM64", 183, 0xD4, 0xD8, 104),
    "x86_64": ("X86_64", 62, 0xF5, 0xF8, 168),
    "riscv64": ("RISCV64", 243, 0x2DA, 0x2DA, 30),
}


def linked_image(executable, isa, nm):
    _, machine, anchor_size, literal_start, literal_size = TARGETS[isa]
    routines = {**ROUTINES, "anchor": LITERAL_ANCHOR}
    image = read_images(executable, nm, machine, 0, 0, routines,
                        extended={"anchor": (anchor_size, literal_start + literal_size)})
    addr, tail = image.pop("anchor")
    image["literals"] = (addr + literal_start, tail[literal_start:])
    return image


def render(images, instructions):
    sections = ["import Init.Data.BitVec.Basic\n", "set_option maxRecDepth 8192\n", "namespace Crypto.AES128CTR\n"]
    for isa, (namespace, *_) in TARGETS.items():
        image = images[isa]
        base = image["ctr"][0]
        sections.append(f"namespace {namespace}\n")
        for routine in ROUTINES:
            address, code = image[routine]
            rows = [", ".join(f"0x{byte:02x}" for byte in insn)
                    for insn in instructions[isa, routine]]
            sections.extend([
                f"def {routine}Offset : Nat := 0x{address - base:x}",
                f"def {routine}Size : Nat := 0x{len(code):x}",
                f"def {routine}Instructions : List (Array UInt8) := [\n  #[" +
                "],\n  #[".join(rows) + "]\n]\n",
            ])
        address, literals = image["literals"]
        sections.append(f"def literalsOffset : Nat := 0x{address - base:x}")
        sections.append(f"def literals : Array UInt8 := {lean_array(literals)}\n")
        sections.append(f"end {namespace}\n")
    sections.append("end Crypto.AES128CTR\n")
    return "\n".join(sections)


def object_text(objdump, path, section):
    data = bytearray()
    listing = subprocess.check_output([objdump, "-s", "-j", section, path], text=True)
    for line in listing.splitlines():
        match = re.fullmatch(r" ([0-9a-f]+) ((?:[0-9a-f]{2,8} ?)+)  +.*", line)
        if match:
            require(int(match[1], 16) == len(data), f"{path}: discontinuous text section")
            data.extend(bytes.fromhex(match[2]))
    require(data, f"{path}: no text section")
    return data


def native_image(path, target, expected, nm, objdump):
    section = "__text" if target.startswith("macos-") else ".text"
    text = object_text(objdump, path, section)
    base = expected["ctr"][0]
    covered = [(addr - base, addr - base + len(data)) for addr, data in expected.values()]
    names = {symbol for symbol, _ in (*ROUTINES.values(), LITERAL_ANCHOR)}
    symbols = {}
    for line in subprocess.check_output([nm, "-n", path], text=True).splitlines():
        match = re.fullmatch(r"([0-9a-f]+) ([Tt]) (_?crypto_aes128_\w+)", line)
        if match and match[3].removeprefix("_") in names:
            name = match[3].removeprefix("_")
            require(name not in symbols, f"{target}: duplicate {name}")
            symbols[name] = int(match[1], 16)
    require(set(symbols) == names, f"{target}: missing AES symbols")
    active = False
    for line in subprocess.check_output([objdump, "-r", path], text=True).splitlines():
        header = re.fullmatch(r"RELOCATION RECORDS FOR \[([\w.]+)\]:", line)
        if header:
            active = header[1] == section
            continue
        if not active or not line or line.startswith("OFFSET"):
            continue
        fields = re.fullmatch(r"([0-9a-f]+)\s+(\w+)\s+(\S+)", line)
        require(fields is not None, f"{target}: malformed text relocation {line}")
        position, kind, symbol = int(fields[1], 16), fields[2], fields[3].removeprefix("_")
        if not any(position < end and position + 4 > start for start, end in covered):
            continue
        require(symbol in symbols, f"{target}: unresolved relocation {symbol}")
        if kind == "IMAGE_REL_ARM64_BRANCH26":
            word, = struct.unpack("<I", chunk(text, position, 4))
            delta = symbols[symbol] - position
            require(word == 0x94000000 and delta % 4 == 0 and -(1 << 27) <= delta < (1 << 27),
                    f"{target}: invalid BL relocation")
            struct.pack_into("<I", text, position, word | ((delta // 4) & ((1 << 26) - 1)))
        elif kind in ("IMAGE_REL_AMD64_REL32", "X86_64_RELOC_BRANCH", "X86_64_RELOC_SIGNED"):
            addend, = struct.unpack("<i", chunk(text, position, 4))
            struct.pack_into("<i", text, position, symbols[symbol] + addend - position - 4)
        else:
            raise ValueError(f"{target}: unsupported relocation {kind}")
    actual = {
        routine: (base + symbols[symbol], chunk(text, symbols[symbol], len(expected[routine][1])))
        for routine, (symbol, _) in ROUTINES.items()
    }
    isa = target.split("-", 1)[1]
    _, _, _, literal_start, literal_size = TARGETS[isa]
    offset = symbols[LITERAL_ANCHOR[0]] + literal_start
    actual["literals"] = (base + offset, chunk(text, offset, literal_size))
    return actual


def read_build_images(build, nm, objdump):
    images = {}
    instructions = {}
    for isa in TARGETS:
        executable = build / f"linux-{isa}" / "runner"
        image = images[isa] = linked_image(executable, isa, nm)
        for routine in ROUTINES:
            address, code = image[routine]
            instructions[isa, routine] = instruction_chunks(isa, executable, address, code, objdump)
    return images, instructions


def recorded_instructions(source):
    """Read the boundaries from the instruction arrays checked by Lean."""
    instructions = {}
    byte_array = r"  #\[0x[0-9a-f]{2}(?:, 0x[0-9a-f]{2})*\]"
    for isa, (namespace, *_) in TARGETS.items():
        region = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
        require(region is not None, f"{isa}: missing AES-128-CTR image namespace")
        for routine in ROUTINES:
            recorded = re.search(
                rf"^def {routine}Instructions : List \(Array UInt8\) := \[\n"
                rf"({byte_array}(?:,\n{byte_array})*)\n\]$",
                region[1],
                re.M,
            )
            require(recorded is not None, f"{isa}: invalid Lean instruction array for {routine}")
            instructions[isa, routine] = [
                bytes(int(value, 16) for value in re.findall(r"0x([0-9a-f]{2})", row))
                for row in recorded[1].splitlines()
            ]
    return instructions


def check(build, nm, root=ROOT, objdump="llvm-objdump", linker="ld.lld"):
    source = (root / IMAGE).read_text()
    instructions = recorded_instructions(source)
    images = {}
    for isa in TARGETS:
        image = images[isa] = linked_image(build / f"linux-{isa}" / "runner", isa, nm)
        for routine in ROUTINES:
            require(b"".join(instructions[isa, routine]) == image[routine][1],
                    f"{isa}: linked {routine} instructions differ from Lean")
    require(source == render(images, instructions),
            "linked AES-128 CTR layout differs from Lean")
    report = {}
    targets = [f"linux-{isa}" for isa in TARGETS] + [
        f"{os}-{isa}" for os in ("windows", "macos") for isa in ("arm64", "x86_64")]
    with tempfile.TemporaryDirectory() as temporary:
        for target in targets:
            os_name, isa = target.split("-", 1)
            directory = build / target
            path = directory / "aes.o"
            obj = path.read_bytes()
            archive = (directory / "libasm-crypto.a").read_bytes()
            require(archive_object(archive, "aes.o") == obj, f"{target}: AES archive member differs")
            symbol = ("_" if os_name == "macos" else "") + ROUTINES["ctr"][0]
            binding = archive_binding(os_name, archive, obj, symbol.encode(), "aes.o")
            expected = images[isa]
            base = expected["ctr"][0]
            record = {}
            if os_name == "linux":
                # Relink the selected archive member to the runner's AES
                # address, including the RV64 relaxation and alignment.
                isolated = Path(temporary) / target
                subprocess.run([linker, "--entry=crypto_aes128_ctr", f"-Ttext={base:#x}", path,
                                "-o", isolated], check=True, capture_output=True)
                actual = linked_image(isolated, isa, nm)
                record.update(entry_address=base, runner_sha256=sha256((directory / "runner").read_bytes()))
            else:
                actual = native_image(path, target, expected, nm, objdump)
            for routine, observed in actual.items():
                require(observed == expected[routine], f"{target}: {routine} bytes or address differ")
            report[target] = {
                **record,
                "archive_sha256": sha256(archive), "object_sha256": sha256(obj), "archive_entry": binding,
                "ranges": {name: {"offset": address - base, "bytes": len(data), "sha256": sha256(data)}
                           for name, (address, data) in actual.items()},
            }
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        print(render(*read_build_images(args.build, "llvm-nm", "llvm-objdump")), end="")
    else:
        print(json.dumps(check(args.build, "llvm-nm"), indent=2))

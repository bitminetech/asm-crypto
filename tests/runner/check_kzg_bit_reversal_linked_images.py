#!/usr/bin/env python3
"""Check the in-place bit reversal leaf against all thirteen built profiles."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp_neg_linked_images import chunks, elf_executable_bytes, relocs_at
import check_x25519_add_linked_images as native

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "lean/Models/KzgBitReversalImage.lean"
LEAF = "crypto_kzg_bit_reversal"
MEMBER = "bls12381.o"
EXPORT = "crypto_kzg_recover_cells_and_kzg_proofs"
LAYOUT = {"arm64": ("arm64", 183, 104), "x86_64": ("x86", 62, 152), "riscv64": ("riscv", 243, 106)}

# Each field is (source-immediate bit, instruction bit, width).
RELOC_FIELDS = {
    "R_RISCV_BRANCH": (4, 13, ((12, 31, 1), (5, 25, 6), (1, 8, 4), (11, 7, 1))),
    "R_RISCV_RVC_BRANCH": (2, 9, ((8, 12, 1), (3, 10, 2), (6, 5, 2), (1, 3, 2), (5, 2, 1))),
    "R_RISCV_RVC_JUMP": (2, 12, ((11, 12, 1), (4, 11, 1), (8, 9, 2), (10, 8, 1),
                                       (6, 7, 1), (7, 6, 1), (1, 3, 3), (5, 2, 1))),
}


def encode_displacement(op, delta, kind):
    width, bits, fields = RELOC_FIELDS[kind]
    require(delta % 2 == 0 and -(1 << (bits - 1)) <= delta < 1 << (bits - 1),
            f"{kind}: displacement {delta} does not fit")
    require(len(op) == width, f"{kind}: wrong instruction size")
    word = int.from_bytes(op, "little")
    if kind == "R_RISCV_BRANCH":
        require(word & 0x7f == 0x63, f"{kind}: wrong opcode")
    elif kind == "R_RISCV_RVC_JUMP":
        require(word & 0xe003 == 0xa001, f"{kind}: wrong opcode")
    else:
        require(word & 0xe003 in (0xc001, 0xe001), f"{kind}: wrong opcode")
    for source, destination, count in fields:
        mask = (1 << count) - 1
        require((word >> destination) & mask == 0, f"{kind}: pre-relocation immediate is not zero")
        word |= ((delta >> source) & mask) << destination
    return word.to_bytes(width, "little")


def resolve_object(path, isa, entry, operations, nm, objdump, section):
    size = sum(map(len, operations))
    relocations = relocs_at(path, entry, size, section, objdump)
    if isa != "riscv64":
        require(not relocations, f"{path}: unexpected local instruction relocations")
        return b"".join(operations)
    targets = {target for _, _, target in relocations}
    symbols = {}
    rows = subprocess.check_output([nm, "-an", path], text=True).splitlines()
    for row in rows:
        match = re.fullmatch(r"([0-9a-f]+) (\S) (\S+)", row)
        if match and match[3] in targets:
            name = match[3]
            require(match[2] == "t", f"{path}: relocation target {name} must be a local code symbol")
            require(name not in symbols, f"{path}: duplicate local relocation target {name}")
            symbols[name] = int(match[1], 16)
    sites = {}
    off = 0
    for operation in operations:
        sites[off] = operation
        off += len(operation)
    seen = set()
    for off, kind, target in relocations:
        require(kind in RELOC_FIELDS and off in sites and off not in seen,
                f"{path}: unexpected RV instruction relocation at {off:#x}")
        require(target in symbols and symbols[target] - entry in sites,
                f"{path}: relocation must target an instruction in {LEAF}")
        sites[off] = encode_displacement(sites[off], symbols[target] - (entry + off), kind)
        seen.add(off)
    return b"".join(sites.values())


def verify(build, nm, objdump, lld, lld_link, ld64):
    receipts, images = {}, {}
    with TemporaryDirectory() as directory:
        for isa, (_, machine, size) in LAYOUT.items():
            platforms = (("linux", ""),) if isa == "riscv64" else tuple(
                (os_name, suffix) for os_name in ("linux", "windows", "macos") for suffix in ("", "-sha")
            )
            for os_name, variant in platforms:
                target = f"{os_name}-{isa}{variant}"
                files = build / f"{os_name}-{isa}"
                member = "bls12381x.o" if variant and isa == "x86_64" else MEMBER
                obj, arc = files / member, files / f"libasm-crypto{variant}.a"
                archive, object_bytes = arc.read_bytes(), obj.read_bytes()
                public = "_" + EXPORT if os_name == "macos" else EXPORT
                binding = native.archive_binding(os_name, archive, object_bytes, public.encode(), member)
                section = "__text" if os_name == "macos" else ".text"
                entry, _ = native.symbol(obj, nm, leaf=LEAF)
                text = bytes(native.object_text(objdump, obj, section))
                raw = text[entry:entry + size]
                require(len(raw) == size, f"{target}: incomplete object symbol")
                resolved = resolve_object(obj, isa, entry, chunks(obj, entry, raw, isa, objdump), nm, objdump, section)
                probe = Path(directory) / target
                if os_name == "linux":
                    command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, arc]
                    reader = lambda p: native.loaded_code(p, machine, size, nm, leaf=LEAF)
                    runner = files / f"runner{variant}"
                elif os_name == "windows":
                    cpu = {"arm64": "arm64", "x86_64": "x64"}[isa]
                    command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", arc]
                    reader = lambda p: native.pe_code(p, isa, size, nm, leaf=LEAF)
                    runner = files / f"runner{variant}.exe"
                else:
                    command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", probe, arc]
                    reader = lambda p: native.macho_code(p, isa, size, nm, leaf=LEAF)
                    runner = None
                subprocess.run(command, check=True)
                address, code = reader(probe)
                require(code == resolved, f"{target}: relink does not match resolved object instructions")
                instructions = chunks(probe, address, code, isa, objdump)
                require(images.setdefault(isa, instructions) == instructions,
                        f"{target}: executable instructions differ within ISA")
                tail = {}
                if isa == "riscv64":
                    tail["relink_return_fetch_suffix"] = checked_fetch_suffix(probe, address + size, target)
                if runner is not None:
                    actual_address, actual = reader(runner)
                    require(actual == code, f"{target}: runner instructions differ from the relink")
                    if isa == "riscv64":
                        tail["runner_return_fetch_suffix"] = checked_fetch_suffix(runner, actual_address + size, target)
                receipts[target] = {
                    "archive_member_entry": binding, "object_sha256": native.sha256(object_bytes),
                    "archive_sha256": native.sha256(archive), "relink_sha256": native.sha256(probe.read_bytes()),
                    "instruction_sha256": native.sha256(code),
                    **({"runner_sha256": native.sha256(runner.read_bytes())} if runner else {}),
                    **tail,
                }
    return receipts, images


RISCV_FETCH_SUFFIX = bytes.fromhex("0100")


def checked_fetch_suffix(executable, address, target):
    suffix = elf_executable_bytes(executable, address, len(RISCV_FETCH_SUFFIX))
    require(suffix == RISCV_FETCH_SUFFIX, f"{target}: {executable.name} return fetch suffix differs")
    return suffix.hex()


def image_source(images):
    lines = ["namespace Crypto.KzgBitReversal"]
    for isa, (name, _, _) in LAYOUT.items():
        lines += ["", f"def {name}Instructions : List (Array UInt8) := ["]
        raw = ["  #[" + ", ".join(f"0x{b:02x}" for b in operation) + "]" for operation in images[isa]]
        lines.extend(row + "," for row in raw[:-1])
        lines.extend([raw[-1], "]"])
    suffix = ", ".join(f"0x{b:02x}" for b in RISCV_FETCH_SUFFIX)
    return "\n".join(lines + ["", f"def riscvFetchSuffix : Array UInt8 := #[{suffix}]",
                              "", "end Crypto.KzgBitReversal", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    reports, images = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / SOURCE).read_text(encoding="utf-8") == image_source(images),
            "bit reversal images differ from the checked Lean source")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    opts = parser.parse_args()
    if opts.derive_image:
        receipts, images = verify(opts.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        opts.derive_image.write_text(image_source(images))
    else:
        receipts = check(opts.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))

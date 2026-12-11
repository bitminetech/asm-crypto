#!/usr/bin/env python3
"""Bind Fr canonical conversion and its checked Montgomery multiply in all seven targets."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at, symbol

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrCanonicalImage.lean"
WRAPPER = "crypto_kzg_fr_canonical"
PUBLIC = "crypto_kzg_recover_cells_and_kzg_proofs"
CALLEE = "crypto_kzg_fr_mul"
MEMBER = "bls12381.o"
LAYOUT = {
    "arm64": ("arm64", 183, 88, 52, 4),
    "x86_64": ("x86", 62, 65, 45, 5),
    "riscv64": ("riscv", 243, 76, 42, 4),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def wrapper_address(path, nm, size=None):
    args = ["-S", "-n"] if size is not None else ["-n"]
    matches = []
    for line in subprocess.check_output([nm, *args, path], text=True).splitlines():
        row = line.split()
        if len(row) == (4 if size is not None else 3) and row[-1].removeprefix("_") == WRAPPER:
            require(row[-2] == "t", f"{path}: {WRAPPER} is not a local text symbol")
            if size is not None:
                require(int(row[1], 16) == size, f"{path}: {WRAPPER} symbol width differs")
            matches.append(int(row[0], 16))
    require(len(matches) == 1, f"{path}: expected exactly one {WRAPPER} symbol")
    return matches[0]


def call_target(code, base, isa):
    _, _, _, offset, width = LAYOUT[isa]
    instruction = code[offset:offset + width]
    if isa == "x86_64":
        require(instruction[0] == 0xe8, "expected the direct CALL rel32 to Fr multiplication")
        displacement = int.from_bytes(instruction[1:], "little", signed=True)
        return base + offset + width + displacement
    word = int.from_bytes(instruction, "little")
    if isa == "arm64":
        require(word >> 26 == 0x25, "expected the direct BL to Fr multiplication")
        displacement = fr.signed(word & 0x3ffffff, 26) * 4
    else:
        require(word & 0xfff == 0xef, "expected the relaxed direct JAL ra to Fr multiplication")
        immediate = ((word >> 31) << 20) | ((word >> 21 & 0x3ff) << 1)
        immediate |= ((word >> 20 & 1) << 11) | (word & 0xff000)
        displacement = fr.signed(immediate, 21)
    return base + offset + displacement


def object_code(obj, os_name, isa, nm, objdump):
    _, _, size, call, _ = LAYOUT[isa]
    entry = wrapper_address(obj, nm, size + 4 if isa == "riscv64" else (size if os_name == "linux" else None))
    section = "__text" if os_name == "macos" else ".text"
    object_size = size + 4 if isa == "riscv64" else size
    section_bytes = bytes(object_text(objdump, obj, section))
    code = section_bytes[entry:entry + object_size]
    require(len(code) == object_size, f"{obj}: incomplete Fr canonical conversion object symbol")
    relocs = fr.relocs_at(obj, entry, object_size, section, objdump)
    if isa == "riscv64":
        require(relocs == [(call, "R_RISCV_CALL_PLT", CALLEE), (call, "R_RISCV_RELAX", "*ABS*")],
                f"{obj}: unexpected Fr canonical conversion relocations: {relocs}")
        require(code[call:call + 8] == bytes.fromhex("97000000e7800000"), f"{obj}: expected AUIPC/JALR ra")
        suffix = section_bytes[entry + object_size:entry + object_size + 2]
        require(len(suffix) == 2, f"{obj}: missing return fetch suffix")
        return code[:call], code[call + 8:], suffix
    relocation = {
        ("windows", "arm64"): (call, "IMAGE_REL_ARM64_BRANCH26", CALLEE),
        ("windows", "x86_64"): (call + 1, "IMAGE_REL_AMD64_REL32", CALLEE),
        ("macos", "x86_64"): (call + 1, "X86_64_RELOC_BRANCH", CALLEE),
    }.get((os_name, isa))
    if relocation:
        require(relocs == [relocation], f"{obj}: unexpected Fr canonical conversion relocation: {relocs}")
        placeholder = "00000094" if isa == "arm64" else "e800000000"
        require(code[call:call + LAYOUT[isa][4]] == bytes.fromhex(placeholder), f"{obj}: invalid unbound call")
    else:
        require(not relocs, f"{obj}: unexpected Fr canonical conversion relocation: {relocs}")
        fr_entry, _ = symbol(obj, nm, leaf=CALLEE)
        require(call_target(code, entry, isa) == fr_entry, f"{obj}: object call points elsewhere")
    return code[:call], code[call + LAYOUT[isa][4]:], None


def check_linked(path, os_name, isa, nm):
    _, machine, size, _, _ = LAYOUT[isa]
    entry = wrapper_address(path, nm, size if os_name == "linux" else None)
    fpe, _ = symbol(path, nm, leaf=CALLEE)
    if os_name == "linux":
        require(struct.unpack_from("<H", path.read_bytes(), 18)[0] == machine, f"{path}: ELF machine differs")
        code = fr.elf_executable_bytes(path, entry, size)
    elif os_name == "windows":
        code = pe_code_at(path, isa, entry, size, leaf=WRAPPER)
    else:
        code = macho_code_at(path, isa, entry, size, leaf=WRAPPER)
    require(call_target(code, entry, isa) == fpe, f"{path}: the wrapper call does not target checked {CALLEE}")
    return entry, code, fpe - entry


def check_callee(path, os_name, isa, base, model):
    operations, delta, suffix = model
    callee_len = fr.LAYOUT[isa][1]
    if os_name == "linux":
        callee = fr.elf_executable_bytes(path, base, callee_len)
        if isa == "riscv64":
            require(fr.elf_executable_bytes(path, base + callee_len, 2).hex() == suffix,
                    f"{path}: Fr multiplication return fetch suffix differs")
        fr.elf_constant(path, base + delta)
    elif os_name == "windows":
        callee = pe_code_at(path, isa, base, callee_len, leaf=CALLEE)
        fr.section_constant(pe_code_at, path, isa, base + delta)
    else:
        callee = macho_code_at(path, isa, base, callee_len, leaf=CALLEE)
        fr.section_constant(macho_code_at, path, isa, base + delta)
    require(callee == b"".join(operations), f"{path}: linked Fr callee bytes differ")


def verify(build, nm, objdump, lld, lld_link, ld64):
    fr_receipts, fr_models = fr.verify(build, nm, objdump, lld, lld_link, ld64)
    receipts, models = {}, {}
    with TemporaryDirectory() as temp:
        for isa, (_, _, size, call, width) in LAYOUT.items():
            platforms = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            variants = ("",) if isa == "riscv64" else ("", "-sha")
            for os_name, variant in ((os, suffix) for os in platforms for suffix in variants):
                target = f"{os_name}-{isa}{variant}"
                folder = build / f"{os_name}-{isa}"
                member_name = "bls12381x.o" if isa == "x86_64" and variant else MEMBER
                obj, archive = folder / member_name, folder / f"libasm-crypto{variant}.a"
                public = "_" + PUBLIC if os_name == "macos" else PUBLIC
                raw_archive, standalone = archive.read_bytes(), obj.read_bytes()
                member = archive_binding(os_name, raw_archive, standalone, public.encode(), member_name)
                before, after, object_suffix = object_code(obj, os_name, isa, nm, objdump)
                probe = Path(temp) / target
                if os_name == "linux":
                    command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, archive]
                    runner = folder / f"runner{variant}"
                elif os_name == "windows":
                    cpu = "arm64" if isa == "arm64" else "x64"
                    command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", archive]
                    runner = folder / f"runner{variant}.exe"
                else:
                    command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", probe, archive]
                    runner = None
                subprocess.run(command, check=True)
                entry, code, delta = check_linked(probe, os_name, isa, nm)
                require(before == code[:call] and after == code[call + width:],
                        f"{target}: instructions outside the call relocation differ from the archive")
                operations = fr.chunks(probe, entry, code, isa, objdump)
                check_callee(probe, os_name, isa, entry + delta, fr_models[isa])
                tail = {}
                if isa == "riscv64":
                    tail["object_return_fetch_suffix"] = object_suffix.hex()
                    tail["relink_return_fetch_suffix"] = fr.elf_executable_bytes(probe, entry + size, 2).hex()
                    require(tail["object_return_fetch_suffix"] == tail["relink_return_fetch_suffix"],
                            f"{target}: object return fetch suffix differs from relink")
                if runner is not None:
                    actual, actual_code, actual_delta = check_linked(runner, os_name, isa, nm)
                    require((actual_code, actual_delta) == (code, delta), f"{target}: runner differs from relink")
                    check_callee(runner, os_name, isa, actual + delta, fr_models[isa])
                    if isa == "riscv64":
                        tail["runner_return_fetch_suffix"] = fr.elf_executable_bytes(runner, actual + size, 2).hex()
                        require(tail["runner_return_fetch_suffix"] == tail["relink_return_fetch_suffix"],
                                f"{target}: runner return fetch suffix differs from relink")
                model = (operations, delta, tail.get("relink_return_fetch_suffix"))
                require(models.setdefault(isa, model) == model,
                        f"{target}: Fr canonical image or callee placement differs within its ISA")
                receipts[target] = {
                    "archive_member_entry": member, "object_sha256": digest(standalone),
                    "archive_sha256": digest(raw_archive), "relink_sha256": digest(probe.read_bytes()),
                    "instruction_sha256": digest(code), "callee_delta": delta,
                    "callee_receipt": fr_receipts[target], **tail,
                    **({"runner_sha256": digest(runner.read_bytes())} if runner is not None else {}),
                }
    return receipts, models, fr_models


def image_source(models):
    source = ["namespace Crypto.Kzg.FrCanonical"]
    for isa, (name, _, _, call, _) in LAYOUT.items():
        code, delta, suffix = models[isa]
        source += ["", f"def {name}FrMulDelta : Int := {delta}", f"def {name}CallOffset : Nat := {call}",
                   f"def {name}Instructions : List (Array UInt8) := ["]
        rows = ["  #[" + ", ".join(f"0x{b:02x}" for b in instruction) + "]" for instruction in code]
        source += [",\n".join(rows), "]"]
        if suffix is not None:
            data = ", ".join(f"0x{b:02x}" for b in bytes.fromhex(suffix))
            source += [f"def {name}FetchSuffix : Array UInt8 := #[{data}]"]
    return "\n".join(source + ["", "end Crypto.Kzg.FrCanonical", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    receipt, models, fr_models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / fr.IMAGE).read_text(encoding="utf-8") == fr.image_source(fr_models),
            "Fr canonical conversion callee image differs from the proved Fr multiplication image")
    require((root / IMAGE).read_text(encoding="utf-8") == image_source(models), "Fr canonical conversion linked image differs")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models, _ = verify(options.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))

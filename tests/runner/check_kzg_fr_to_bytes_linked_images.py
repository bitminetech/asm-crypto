#!/usr/bin/env python3
"""Bind Fr serialization to its canonical conversion and Montgomery multiply in each build."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
import check_kzg_fr_canonical_linked_images as canonical
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrToBytesImage.lean"
WRAPPER = "crypto_kzg_fr_to_bytes"
CALLEE = canonical.WRAPPER
PUBLIC = canonical.PUBLIC
MEMBER = canonical.MEMBER
LAYOUT = {
    "arm64": ("arm64", 183, 108, 40, 4),
    "x86_64": ("x86", 62, 87, 21, 5),
    "riscv64": ("riscv", 243, 330, 32, 4),
}


def entry(path, nm, size=None):
    flags = ("-S", "-n") if size is not None else ("-n",)
    matches = [line.split() for line in subprocess.check_output([nm, *flags, path], text=True).splitlines()
               if line.split() and line.split()[-1].removeprefix("_") == WRAPPER]
    require(len(matches) == 1, f"{path}: expected one {WRAPPER} symbol")
    row = matches[0]
    require(len(row) == (4 if size is not None else 3) and row[-2] == "t", f"{path}: invalid local symbol")
    if size is not None:
        require(int(row[1], 16) == size, f"{path}: {WRAPPER} symbol width differs")
    return int(row[0], 16)


def call_target(code, address, isa):
    _, _, _, offset, width = LAYOUT[isa]
    word = int.from_bytes(code[offset:offset + width], "little")
    if isa == "x86_64":
        require(word & 0xff == 0xe8, "expected CALL rel32 to Fr canonical conversion")
        return address + offset + width + fr.signed(word >> 8, 32)
    if isa == "arm64":
        require(word >> 26 == 0x25, "expected BL to Fr canonical conversion")
        displacement = fr.signed(word & 0x3ffffff, 26) * 4
    else:
        require(word & 0xfff == 0xef, "expected JAL ra to Fr canonical conversion")
        immediate = ((word >> 31) << 20) | ((word >> 21 & 0x3ff) << 1)
        immediate |= ((word >> 20 & 1) << 11) | (word & 0xff000)
        displacement = fr.signed(immediate, 21)
    return address + offset + displacement


def object_parts(path, os_name, isa, nm, objdump):
    _, _, size, call, width = LAYOUT[isa]
    object_width = 8 if isa == "riscv64" else width
    object_size = size + object_width - width
    address = entry(path, nm, object_size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    code = bytes(object_text(objdump, path, section))[address:address + object_size]
    require(len(code) == object_size, f"{path}: incomplete Fr serialization symbol")
    relocations = fr.relocs_at(path, address, object_size, section, objdump)
    expected = {
        ("linux", "riscv64"): [(call, "R_RISCV_CALL_PLT", CALLEE), (call, "R_RISCV_RELAX", "*ABS*")],
        ("windows", "arm64"): [(call, "IMAGE_REL_ARM64_BRANCH26", CALLEE)],
        ("windows", "x86_64"): [(call + 1, "IMAGE_REL_AMD64_REL32", CALLEE)],
        ("macos", "x86_64"): [(call + 1, "X86_64_RELOC_BRANCH", CALLEE)],
    }.get((os_name, isa), [])
    require(relocations == expected, f"{path}: unexpected Fr serialization relocations {relocations}")
    if expected:
        placeholder = {"riscv64": "97000000e7800000", "arm64": "00000094", "x86_64": "e800000000"}[isa]
        require(code[call:call + object_width] == bytes.fromhex(placeholder), f"{path}: wrong call placeholder")
    else:
        require(call_target(code, address, isa) == canonical.wrapper_address(path, nm),
                f"{path}: static call points outside Fr canonical conversion")
    return code[:call], code[call + object_width:]


def linked_code(path, os_name, isa, nm, canonical_models, fr_models):
    _, machine, size, _, _ = LAYOUT[isa]
    address = entry(path, nm, size if os_name == "linux" else None)
    if os_name == "linux":
        require(struct.unpack_from("<H", path.read_bytes(), 18)[0] == machine, f"{path}: ELF machine differs")
        code = fr.elf_executable_bytes(path, address, size)
    elif os_name == "windows":
        code = pe_code_at(path, isa, address, size, leaf=WRAPPER)
    else:
        code = macho_code_at(path, isa, address, size, leaf=WRAPPER)
    child_entry, child_code, inner_delta = canonical.check_linked(path, os_name, isa, nm)
    child_ops, expected_delta = canonical_models[isa]
    require((child_code, inner_delta) == (b"".join(child_ops), expected_delta), f"{path}: canonical callee differs")
    require(call_target(code, address, isa) == child_entry, f"{path}: call targets another symbol")
    canonical.check_callee(path, os_name, isa, child_entry + inner_delta, fr_models[isa])
    return address, code, child_entry - address


def verify(build, nm, objdump, lld, lld_link, ld64):
    child_receipts, child_models, fr_models = canonical.verify(build, nm, objdump, lld, lld_link, ld64)
    receipts, models = {}, {}
    with TemporaryDirectory() as temp:
        for target, child in child_receipts.items():
            os_name, isa = target.split("-", 1)
            _, _, size, call, width = LAYOUT[isa]
            folder = build / target
            obj, archive = folder / MEMBER, folder / "libasm-crypto.a"
            raw_archive, standalone = archive.read_bytes(), obj.read_bytes()
            public = "_" + PUBLIC if os_name == "macos" else PUBLIC
            require(archive_object(raw_archive, MEMBER) == standalone, f"{target}: archive member differs")
            member = archive_binding(os_name, raw_archive, standalone, public.encode(), MEMBER)
            before, after = object_parts(obj, os_name, isa, nm, objdump)
            probe = Path(temp) / target
            runner = None
            if os_name == "linux":
                command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, archive]
                runner = folder / "runner"
            elif os_name == "windows":
                cpu = "arm64" if isa == "arm64" else "x64"
                command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console", "/nodefaultlib",
                           "/timestamp:0", "/debug:dwarf", f"/out:{probe}", archive]
                runner = folder / "runner.exe"
            else:
                command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0", "-no_uuid",
                           "-e", public, "-u", public, "-o", probe, archive]
            subprocess.run(command, check=True)
            address, code, delta = linked_code(probe, os_name, isa, nm, child_models, fr_models)
            require(before == code[:call] and after == code[call + width:], f"{target}: nonrelocated bytes differ")
            operations = fr.chunks(probe, address, code, isa, objdump)
            require(models.setdefault(isa, (operations, delta)) == (operations, delta), f"{target}: model differs")
            receipt = {
                "archive_member_entry": member, "object_sha256": canonical.digest(standalone),
                "archive_sha256": canonical.digest(raw_archive), "instruction_sha256": canonical.digest(code),
                "relink_sha256": canonical.digest(probe.read_bytes()), "callee_delta": delta, "callee_receipt": child,
            }
            if isa == "riscv64":
                receipt["relink_return_fetch_suffix"] = fr.elf_executable_bytes(probe, address + size, 2).hex()
            if runner is not None:
                actual, actual_code, actual_delta = linked_code(runner, os_name, isa, nm, child_models, fr_models)
                require((actual_code, actual_delta) == (code, delta), f"{target}: runner differs from relink")
                receipt["runner_sha256"] = canonical.digest(runner.read_bytes())
                if isa == "riscv64":
                    receipt["runner_return_fetch_suffix"] = fr.elf_executable_bytes(runner, actual + size, 2).hex()
            receipts[target] = receipt
    return receipts, models, child_models, fr_models


def image_source(models):
    lines = ["namespace Crypto.Kzg.FrToBytes"]
    for isa, (name, _, _, call, _) in LAYOUT.items():
        code, delta = models[isa]
        lines += ["", f"def {name}CanonicalDelta : Int := {delta}", f"def {name}CallOffset : Nat := {call}",
                  f"def {name}Instructions : List (Array UInt8) := ["]
        instructions = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in code]
        lines += [",\n".join(instructions), "]"]
    return "\n".join(lines + ["", "end Crypto.Kzg.FrToBytes", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    receipts, models, child_models, fr_models = verify(build, nm, objdump, lld, lld_link, ld64)
    for module, image in [(IMAGE, image_source(models)), (canonical.IMAGE, canonical.image_source(child_models)),
                          (fr.IMAGE, fr.image_source(fr_models))]:
        require((root / module).read_text(encoding="utf-8") == image, f"{module}: proved image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image is None:
        receipts = check(options.build, "llvm-nm", ROOT)
    else:
        receipts, models, _, _ = verify(options.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        options.derive_image.write_text(image_source(models), encoding="utf-8")
    print(json.dumps(receipts, indent=2, sort_keys=True))

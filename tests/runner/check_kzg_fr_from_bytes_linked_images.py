#!/usr/bin/env python3
"""Bind Fr canonical scalar parser and its checked Montgomery multiply in all seven targets."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
import check_kzg_fr_mul_linked_images as fr
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at, symbol

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgFrFromBytesImage.lean"
WRAPPER = "crypto_kzg_fr_from_bytes"
PUBLIC = "crypto_kzg_recover_cells_and_kzg_proofs"
CALLEE = "crypto_kzg_fr_mul"
MEMBER = "bls12381.o"
LAYOUT = {
    "arm64": ("arm64", 183, 188, 112, 4),
    "x86_64": ("x86", 62, 171, 126, 5),
    "riscv64": ("riscv", 243, 504, 436, 4),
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


POOL_SITES = {"arm64": 60, "x86_64": 119, "riscv64": 326}
BRANCH_SITES = {"arm64": (88, 152), "x86_64": (110, 151), "riscv64": (416, 472)}
X86_COMPARISONS = (67, 79, 91, 103)
R2 = (2**512 % fr.P).to_bytes(32, "little")


def rip_target(code, base, off, prefix):
    require(code[off:off + 3] == bytes.fromhex(prefix), f"RIP-relative opcode differs at {off}")
    return base + off + 7 + int.from_bytes(code[off + 3:off + 7], "little", signed=True)


def branch_target(code, base, isa):
    off, _ = BRANCH_SITES[isa]
    if isa == "x86_64":
        require(code[off] == 0x73, "expected JAE on the no-borrow path")
        return base + off + 2 + fr.signed(code[off + 1], 8)
    word, = struct.unpack_from("<I", code, off)
    if isa == "arm64":
        require(word & 0xff00001f == 0x54000002, "expected B.HS on the no-borrow path")
        return base + off + fr.signed(word >> 5 & 0x7ffff, 19) * 4
    require(word & 0x01fff07f == 0x00028063, "expected BEQ t0, zero on the no-borrow path")
    imm = ((word >> 31) << 12) | ((word >> 7 & 1) << 11)
    imm |= ((word >> 25 & 0x3f) << 5) | ((word >> 8 & 0xf) << 1)
    return base + off + fr.signed(imm, 13)


def r2_target(code, base, isa):
    off = POOL_SITES[isa]
    if isa == "x86_64":
        r2 = rip_target(code, base, off, "488d15")
        for limb, compare in enumerate(X86_COMPARISONS):
            target = rip_target(code, base, compare, "482b05" if limb == 0 else "481b05")
            require(target == r2 - 72 + 8 * limb, f"comparison limb {limb} does not read the scalar record")
        return r2
    first, second = struct.unpack_from("<II", code, off)
    add_off = LAYOUT[isa][3] - 4
    add, = struct.unpack_from("<I", code, add_off)
    if isa == "arm64":
        require(first & 0x9f00001f == 0x1000000f, "expected ADR of the scalar record into x15")
        require(second == 0xa9400de2, "expected first LDP of the scalar modulus from x15")
        require(add == 0x910121e2, "expected ADD x2, x15, #72")
        displacement = fr.signed(((first >> 5 & 0x7ffff) << 2) | (first >> 29 & 3), 21)
    else:
        require(first & 0xfff == 0xe97 and second & 0xfffff == 0xe8e93,
                "expected AUIPC/ADDI into t4")
        require(add == 0x048e8613, "expected ADDI a2, t4, 72")
        displacement = fr.signed(first >> 12, 20) * 4096 + fr.signed(second >> 20, 12)
    return base + off + displacement + 72


def object_provenance(obj, os_name, isa, linked, nm, objdump):
    _, _, size, site, width = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (4 if isa == "riscv64" else 0)
    entry = wrapper_address(obj, nm, original_size if os_name == "linux" else None)
    text = bytes(object_text(objdump, obj, section))
    raw = text[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: incomplete canonical scalar parser entry")
    relocations = fr.relocs_at(obj, entry, original_size, section, objdump)
    pool = POOL_SITES[isa]
    candidate = bytearray(linked)
    branch_offset, failure = BRANCH_SITES[isa]
    if isa == "riscv64":
        expected = [(pool, "R_RISCV_PCREL_HI20"), (pool, "R_RISCV_RELAX"),
                    (pool + 4, "R_RISCV_PCREL_LO12_I"), (pool + 4, "R_RISCV_RELAX"),
                    (branch_offset, "R_RISCV_BRANCH"), (site, "R_RISCV_CALL_PLT"), (site, "R_RISCV_RELAX")]
        require([(offset, kind) for offset, kind, _ in relocations] == expected,
                f"{obj}: unexpected RISC-V canonical scalar parser relocations")
        require(relocations[5][2] == CALLEE and all(relocations[i][2] == "*ABS*" for i in (1, 3, 6)),
                f"{obj}: unexpected RISC-V relocation target")
        symbols = dict((row.split()[-1], int(row.split()[0], 16)) for row in
                       subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                       if re.match(r"^[0-9a-f]+ [a-zA-Z] ", row))
        require(symbols[relocations[2][2]] == entry + pool, f"{obj}: incorrect paired relocation site")
        record = symbols[relocations[0][2]]
        require(raw[pool:pool + 8] == bytes.fromhex("970e0000938e0e00"), f"{obj}: invalid pool relocation pair")
        require(symbols[relocations[4][2]] == entry + failure + 4, f"{obj}: failure relocation has wrong target")
        require(branch_target(raw, entry, isa) in (entry + branch_offset, entry + failure + 4),
                f"{obj}: unexpected branch relocation addend")
        candidate[branch_offset:branch_offset + 4] = raw[branch_offset:branch_offset + 4]
        require(raw[site:site + 8] == bytes.fromhex("97000000e7800000"), f"{obj}: invalid callable pair")
        candidate[pool:pool + 8] = raw[pool:pool + 8]
        candidate[site:site + width] = raw[site:site + 8]
    else:
        expected = []
        branch = {
            ("windows", "arm64"): (site, "IMAGE_REL_ARM64_BRANCH26", CALLEE),
            ("windows", "x86_64"): (site + 1, "IMAGE_REL_AMD64_REL32", CALLEE),
            ("macos", "x86_64"): (site + 1, "X86_64_RELOC_BRANCH", CALLEE),
        }.get((os_name, isa))
        signed_pool = os_name == "macos" and isa == "x86_64"
        if branch:
            expected.append(branch)
            placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
            require(raw[site:site + width] == placeholder, f"{obj}: invalid direct call relocation bytes")
            candidate[site:site + width] = placeholder
        else:
            target, _ = symbol(obj, nm, leaf=CALLEE)
            require(call_target(raw, entry, isa) == target, f"{obj}: object call has wrong target")
        if signed_pool:
            for pc in (*X86_COMPARISONS, pool):
                expected.append((pc + 3, "X86_64_RELOC_SIGNED", "_" + PUBLIC))
                candidate[pc + 3:pc + 7] = raw[pc + 3:pc + 7]
            record = text.find(fr.CONSTANT)
            require(record >= 0 and record == text.rfind(fr.CONSTANT), f"{obj}: ambiguous scalar record")
        else:
            record = r2_target(raw, entry, isa) - 72
        require(branch_target(raw, entry, isa) == entry + failure, f"{obj}: object branch has wrong target")
        require(sorted(relocations) == sorted(expected), f"{obj}: unexpected canonical scalar parser relocations")
    require(text[record:record + len(fr.CONSTANT)] == fr.CONSTANT and text[record + 72:record + 104] == R2,
            f"{obj}: scalar record or Montgomery encoding multiplier differs")
    require(raw == candidate, f"{obj}: bytes differ outside the checked relocations")


def r2_bytes(path, os_name, isa, address):
    if os_name == "linux":
        return fr.elf_executable_bytes(path, address, len(R2))
    reader = pe_code_at if os_name == "windows" else macho_code_at
    return reader(path, isa, address, len(R2), leaf="Fr radix squared")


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
    require(branch_target(code, entry, isa) == entry + BRANCH_SITES[isa][1], f"{path}: failure target differs")
    return entry, code, fpe - entry


def check_callee(path, os_name, isa, base, model):
    operations, delta = model
    callee_len = fr.LAYOUT[isa][1]
    if os_name == "linux":
        callee = fr.elf_executable_bytes(path, base, callee_len)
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
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                obj, archive = folder / MEMBER, folder / "libasm-crypto.a"
                public = "_" + PUBLIC if os_name == "macos" else PUBLIC
                raw_archive, standalone = archive.read_bytes(), obj.read_bytes()
                require(archive_object(raw_archive, MEMBER) == standalone, f"{target}: archive member differs")
                member = archive_binding(os_name, raw_archive, standalone, public.encode(), MEMBER)
                probe = Path(temp) / target
                if os_name == "linux":
                    command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, archive]
                    runner = folder / "runner"
                elif os_name == "windows":
                    cpu = "arm64" if isa == "arm64" else "x64"
                    command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", archive]
                    runner = folder / "runner.exe"
                else:
                    command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", probe, archive]
                    runner = None
                subprocess.run(command, check=True)
                entry, code, delta = check_linked(probe, os_name, isa, nm)
                object_provenance(obj, os_name, isa, code, nm, objdump)
                r2_address = r2_target(code, entry, isa)
                require(r2_address == entry + delta + fr_models[isa][1] + 72,
                        f"{target}: the wrapper must use the R2 of its callee's modulus record")
                require(r2_bytes(probe, os_name, isa, r2_address) == R2, f"{target}: incorrect linked R2")
                operations = fr.chunks(probe, entry, code, isa, objdump)
                require(models.setdefault(isa, (operations, delta, r2_address - entry)) == (operations, delta, r2_address - entry),
                        f"{target}: Fr canonical parser or callee placement differs within its ISA")
                check_callee(probe, os_name, isa, entry + delta, fr_models[isa])
                tail = {}
                if isa == "riscv64":
                    tail["relink_return_fetch_suffix"] = fr.elf_executable_bytes(probe, entry + size, 2).hex()
                if runner is not None:
                    actual, actual_code, actual_delta = check_linked(runner, os_name, isa, nm)
                    require((actual_code, actual_delta) == (code, delta), f"{target}: runner differs from relink")
                    check_callee(runner, os_name, isa, actual + delta, fr_models[isa])
                    require(r2_bytes(runner, os_name, isa, actual + r2_address - entry) == R2,
                            f"{target}: runner R2 differs")
                    if isa == "riscv64":
                        tail["runner_return_fetch_suffix"] = fr.elf_executable_bytes(runner, actual + size, 2).hex()
                receipts[target] = {
                    "archive_member_entry": member, "object_sha256": digest(standalone),
                    "archive_sha256": digest(raw_archive), "relink_sha256": digest(probe.read_bytes()),
                    "instruction_sha256": digest(code), "callee_delta": delta,
                    "callee_receipt": fr_receipts[target], "r2_delta": r2_address - entry,
                    "r2_sha256": digest(R2), **tail,
                    **({"runner_sha256": digest(runner.read_bytes())} if runner is not None else {}),
                }
    return receipts, models, fr_models


def image_source(models):
    source = ["namespace Crypto.Kzg.FrFromBytes"]
    for isa, (name, _, _, call, _) in LAYOUT.items():
        code, delta, r2_delta = models[isa]
        source += ["", f"def {name}FrMulDelta : Int := {delta}", f"def {name}CallOffset : Nat := {call}",
                   f"def {name}R2Offset : Nat := {r2_delta}",
                   f"def {name}CompareOffset : Nat := {BRANCH_SITES[isa][0]}",
                   f"def {name}RejectOffset : Nat := {BRANCH_SITES[isa][1]}",
                   f"def {name}Instructions : List (Array UInt8) := ["]
        rows = ["  #[" + ", ".join(f"0x{b:02x}" for b in instruction) + "]" for instruction in code]
        source += [",\n".join(rows), "]"]
    return "\n".join(source + ["", "end Crypto.Kzg.FrFromBytes", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    receipt, models, fr_models = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / fr.IMAGE).read_text(encoding="utf-8") == fr.image_source(fr_models),
            "Fr canonical scalar parser callee image differs from the proved Fr multiplication image")
    require((root / IMAGE).read_text(encoding="utf-8") == image_source(models), "Fr canonical scalar parser linked image differs")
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

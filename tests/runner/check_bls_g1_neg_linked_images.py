#!/usr/bin/env python3
"""Bind G1 negation and its checked Fp callee in all seven targets."""

import argparse
import hashlib
import json
import re
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_arm64_artifacts as artifacts
from check_arm64_artifacts import archive_object, require
import check_bls_fp_neg_standard_linked_images as fp
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at, symbol

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/BlsG1NegImage.lean"
G1 = "crypto_bls_g1_neg"
FP = "crypto_bls_fp_neg"
MEMBER = "bls12381.o"
LAYOUT = {
    "arm64": ("arm64", 183, 184, 144, 4),
    "x86_64": ("x86", 62, 328, 303, 5),
    "riscv64": ("riscv", 243, 152, 116, 4),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def public_address(path, nm, size=None):
    args = ["-S", "-n"] if size is not None else ["-n"]
    matches = []
    for line in subprocess.check_output([nm, *args, path], text=True).splitlines():
        row = line.split()
        if len(row) == (4 if size is not None else 3) and row[-1].removeprefix("_") == G1:
            require(row[-2] == "T", f"{path}: {G1} is not a public text symbol")
            if size is not None:
                require(int(row[1], 16) == size, f"{path}: {G1} symbol width differs")
            matches.append(int(row[0], 16))
    require(len(matches) == 1, f"{path}: expected exactly one {G1} symbol")
    return matches[0]


def call_target(code, base, isa):
    _, _, _, offset, width = LAYOUT[isa]
    instruction = code[offset:offset + width]
    if isa == "x86_64":
        require(instruction[0] == 0xe8, "expected the direct CALL rel32 to Fp negation")
        displacement = int.from_bytes(instruction[1:], "little", signed=True)
        return base + offset + width + displacement
    word = int.from_bytes(instruction, "little")
    if isa == "arm64":
        require(word >> 26 == 0x25, "expected the direct BL to Fp negation")
        displacement = fp.signed(word & 0x3ffffff, 26) * 4
    else:
        require(word & 0xfff == 0xef, "expected the relaxed direct JAL ra to Fp negation")
        immediate = ((word >> 31) << 20) | ((word >> 21 & 0x3ff) << 1)
        immediate |= ((word >> 20 & 1) << 11) | (word & 0xff000)
        displacement = fp.signed(immediate, 21)
    return base + offset + displacement


def object_code(obj, os_name, isa, nm, objdump):
    _, _, size, call, _ = LAYOUT[isa]
    entry = public_address(obj, nm, size + 4 if isa == "riscv64" else (size if os_name == "linux" else None))
    section = "__text" if os_name == "macos" else ".text"
    object_size = size + 4 if isa == "riscv64" else size
    code = bytes(object_text(objdump, obj, section))[entry:entry + object_size]
    require(len(code) == object_size, f"{obj}: incomplete G1 negation object symbol")
    relocs = fp.relocs_at(obj, entry, object_size, section, objdump)
    if isa == "riscv64":
        require(relocs == [(call, "R_RISCV_CALL_PLT", FP), (call, "R_RISCV_RELAX", "*ABS*")],
                f"{obj}: unexpected G1 negation relocations: {relocs}")
        require(code[call:call + 8] == bytes.fromhex("97000000e7800000"), f"{obj}: expected AUIPC/JALR ra")
        return code[:call], code[call + 8:]
    relocation = {
        ("windows", "arm64"): (call, "IMAGE_REL_ARM64_BRANCH26", FP),
        ("windows", "x86_64"): (call + 1, "IMAGE_REL_AMD64_REL32", FP),
        ("macos", "x86_64"): (call + 1, "X86_64_RELOC_BRANCH", FP),
    }.get((os_name, isa))
    if relocation:
        require(relocs == [relocation], f"{obj}: unexpected G1 negation relocation: {relocs}")
        placeholder = "00000094" if isa == "arm64" else "e800000000"
        require(code[call:call + LAYOUT[isa][4]] == bytes.fromhex(placeholder), f"{obj}: invalid unbound call")
    else:
        require(not relocs, f"{obj}: unexpected G1 negation relocation: {relocs}")
        fp_entry, _ = symbol(obj, nm, leaf=FP)
        require(call_target(code, entry, isa) == fp_entry, f"{obj}: object call points elsewhere")
    return code[:call], code[call + LAYOUT[isa][4]:]


def check_linked(path, os_name, isa, nm):
    _, machine, size, _, _ = LAYOUT[isa]
    entry = public_address(path, nm, size if os_name == "linux" else None)
    fpe, _ = symbol(path, nm, leaf=FP)
    if os_name == "linux":
        require(struct.unpack_from("<H", path.read_bytes(), 18)[0] == machine, f"{path}: ELF machine differs")
        code = fp.elf_executable_bytes(path, entry, size)
    elif os_name == "windows":
        code = pe_code_at(path, isa, entry, size, leaf=G1)
    else:
        code = macho_code_at(path, isa, entry, size, leaf=G1)
    require(call_target(code, entry, isa) == fpe, f"{path}: the public call does not target checked {FP}")
    return entry, code, fpe - entry


def check_callee(path, os_name, isa, base, model):
    operations, delta = model
    callee_len = fp.LAYOUT[isa][1]
    if os_name == "linux":
        callee = fp.elf_executable_bytes(path, base, callee_len)
        fp.elf_constant(path, base + delta)
    elif os_name == "windows":
        callee = pe_code_at(path, isa, base, callee_len, leaf=FP)
        fp.section_constant(pe_code_at, path, isa, base + delta)
    else:
        callee = macho_code_at(path, isa, base, callee_len, leaf=FP)
        fp.section_constant(macho_code_at, path, isa, base + delta)
    require(callee == b"".join(operations), f"{path}: linked Fp callee bytes differ")


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    fp_receipts, fp_models = fp.verify(build, nm, objdump, lld, lld_link, ld64, accelerated)
    receipts, models = {}, {}
    with TemporaryDirectory() as temp:
        for isa, (_, _, size, call, width) in LAYOUT.items():
            if accelerated and isa == "riscv64":
                continue
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "windows", "macos"):
                target = f"{os_name}-{isa}"
                folder = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else MEMBER
                artifacts.CORE_OBJECTS = tuple(
                    "sha256x.o" if accelerated and name == "sha256.o" else
                    member_name if name == "bls12381.o" else name
                    for name in ("sha256.o", "keccak.o", "hmac.o", "aes.o", "secp256k1.o",
                                 "chacha20.o", "x25519.o", "p256.o", "sha512.o", "ed25519.o", "bls12381.o"))
                obj, archive = folder / member_name, folder / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                public = "_" + G1 if os_name == "macos" else G1
                raw_archive, standalone = archive.read_bytes(), obj.read_bytes()
                require(archive_object(raw_archive, member_name) == standalone, f"{target}: archive member differs")
                member = archive_binding(os_name, raw_archive, standalone, public.encode(), member_name)
                before, after = object_code(obj, os_name, isa, nm, objdump)
                probe = Path(temp) / target
                if os_name == "linux":
                    command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, archive]
                    runner = folder / ("runner-sha" if accelerated else "runner")
                elif os_name == "windows":
                    cpu = "arm64" if isa == "arm64" else "x64"
                    command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", archive]
                    runner = folder / ("runner-sha.exe" if accelerated else "runner.exe")
                else:
                    command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", probe, archive]
                    runner = None
                subprocess.run(command, check=True)
                entry, code, delta = check_linked(probe, os_name, isa, nm)
                require(before == code[:call] and after == code[call + width:],
                        f"{target}: instructions outside the call relocation differ from the archive")
                operations = fp.chunks(probe, entry, code, isa, objdump)
                require(models.setdefault(isa, (operations, delta)) == (operations, delta),
                        f"{target}: G1 image or callee placement differs within its ISA")
                check_callee(probe, os_name, isa, entry + delta, fp_models[isa])
                tail = {}
                if isa == "riscv64":
                    tail["relink_return_fetch_suffix"] = fp.elf_executable_bytes(probe, entry + size, 2).hex()
                if runner is not None:
                    actual, actual_code, actual_delta = check_linked(runner, os_name, isa, nm)
                    require((actual_code, actual_delta) == (code, delta), f"{target}: runner differs from relink")
                    check_callee(runner, os_name, isa, actual + delta, fp_models[isa])
                    if isa == "riscv64":
                        tail["runner_return_fetch_suffix"] = fp.elf_executable_bytes(runner, actual + size, 2).hex()
                receipts[target] = {
                    "archive_member_entry": member, "object_sha256": digest(standalone),
                    "archive_sha256": digest(raw_archive), "relink_sha256": digest(probe.read_bytes()),
                    "instruction_sha256": digest(code), "callee_delta": delta,
                    "callee_receipt": fp_receipts[target], **tail,
                    **({"runner_sha256": digest(runner.read_bytes())} if runner is not None else {}),
                }
    return receipts, models, fp_models


def image_source(models):
    source = ["namespace Crypto.BlsG1Neg"]
    for isa, (name, _, _, call, _) in LAYOUT.items():
        code, delta = models[isa]
        source += ["", f"def {name}FpNegDelta : Int := {delta}", f"def {name}CallOffset : Nat := {call}",
                   f"def {name}Instructions : List (Array UInt8) := ["]
        rows = ["  #[" + ", ".join(f"0x{b:02x}" for b in instruction) + "]" for instruction in code]
        source += [",\n".join(rows), "]"]
    return "\n".join(source + ["", "end Crypto.BlsG1Neg", ""])


def lean_arrays(path, declaration):
    source = path.read_text(encoding="utf-8")
    match = re.search(r"def " + re.escape(declaration) + r"\s*:[^:]*? := \[([\s\S]*?)\n\]", source)
    require(match is not None, f"missing checked image {declaration}")
    return [bytes(int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", a))
            for a in re.findall(r"#\[([^]]*)\]", match.group(1))]


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    require(Path(build).resolve() == (Path(root) / "build").resolve(), "build must be candidate build")
    fp.check(build, nm, root, accelerated=False)
    fp.check(build, nm, root, accelerated=True)
    receipt, models, fp_models = verify(build, nm, objdump, lld, lld_link, ld64)
    accelerated, fast_models, _ = verify(build, nm, objdump, lld, lld_link, ld64, True)
    root = Path(root)
    model_root = root / "lean/Proofs/BlsG1Neg"
    expected = {
        "arm64": (lean_arrays(model_root / "ARM64ActualCode.lean", "image"), 59136),
        "riscv64": (lean_arrays(model_root / "RISCV64ActualCode.lean", "image"), 44592),
    }
    xfile = model_root / "X86Profiles.lean"
    prefix, suffix = lean_arrays(xfile, "commonPrefix"), lean_arrays(xfile, "suffix")
    xsource = xfile.read_text(encoding="utf-8")
    require("if accelerated then 71472 else 71584" in xsource and
            "if accelerated then #[0xe8, 0xfc, 0x15, 0x01, 0x00] else #[0xe8, 0x6c, 0x16, 0x01, 0x00]" in xsource,
            "x86 checked call bytes or relative child base differ")
    expected["x86_64"] = (prefix + [bytes.fromhex("e86c160100")] + suffix, 71584)
    require(models == expected, "baseline parent model or child displacement differs from checked proof")
    fast_expected = {"arm64": expected["arm64"],
                     "x86_64": (prefix + [bytes.fromhex("e8fc150100")] + suffix, 71472)}
    require(fast_models == fast_expected, "accelerated parent model or child displacement differs from checked proof")
    for target, evidence in accelerated.items():
        receipt[target + "-sha"] = evidence
    require(len(receipt) == 13, "expected all 13 target claims")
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

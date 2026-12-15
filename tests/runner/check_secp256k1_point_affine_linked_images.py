#!/usr/bin/env python3
"""Bind secp256k1 homogeneous conversion, both callees, literals and all five callers."""
import argparse
import json
import re
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at
from check_modular_add_linked_images import TARGETS, source_bytes
from check_x86_sha256_artifacts import archive_binding
from check_secp256k1_point_affine_callers import check as check_callers

from check_p256_point_affine_linked_images import literal_address
from check_x25519_add_linked_images import macho_code_at, pe_code_at

ROOT = Path(__file__).resolve().parents[2]

SIZES = {"arm64": 144, "x86_64": 149, "riscv64": 116}
LITERALS = {"arm64": (28, 48), "x86_64": (14, 61), "riscv64": (20, 42)}
REGS = {"arm64": (21, 1), "x86_64": (bytes.fromhex("4c8d3d"), bytes.fromhex("488d35")), "riscv64": (21, 11)}
MODEL = "lean/Models/Secp256k1PointAffineImage.lean"
POWER = "lean/Models/Secp256k1ModPowImage.lean"
MULTIPLICATION = "lean/Models/Ed25519ScalarMulImage.lean"
ENTRY = "crypto_secp256k1_point_affine"
POW = "crypto_secp256k1_mod_pow"
MUL = "crypto_secp256k1_mod_mul"
P = 2**256 - 2**32 - 977
TABLES = (P.to_bytes(32, "little") + (-pow(P, -1, 2**64) % 2**64).to_bytes(8, "little")
          + (2**256 % P).to_bytes(32, "little") + (2**512 % P).to_bytes(32, "little"),
          (P - 2).to_bytes(32, "little"))


def image_at(binary, os_name, isa, children, nm, objdump):
    entry, raw = region(os_name, binary, isa, ENTRY, SIZES[isa], nm)
    code = chunks(binary, entry, raw, isa, objdump)
    targets = []
    for child, expected in zip((POW, MUL), children, strict=True):
        start, actual = region(os_name, binary, isa, child, len(expected), nm)
        require(actual == expected, f"{binary}: {child} differs from the checked image")
        targets.append(start)
    branches = calls(code, entry, isa)
    require([address for _, address in branches] == [targets[0]] + 3 * [targets[1]],
            f"{binary}: affine child targets differ")
    powers = calls(chunks(binary, targets[0], children[0], isa, objdump), targets[0], isa)
    require([address for _, address in powers] == [targets[1]] * 2, f"{binary}: nested multiplication differs")
    if isa == "riscv64":
        for start, image in zip([entry] + targets, (raw, *children), strict=True):
            require(elf_executable_bytes(binary, start + len(image), 2) == bytes.fromhex("1300"),
                    f"{binary}: compressed return fetch suffix differs at {start:#x}")
    offsets = []
    for loc, reg, table in zip(LITERALS[isa], REGS[isa], TABLES, strict=True):
        address = literal_address(isa, raw, entry, loc, reg)
        if os_name == "linux":
            data = elf_executable_bytes(binary, address, len(table))
        else:
            extract = pe_code_at if os_name == "windows" else macho_code_at
            data = extract(binary, isa, address, len(table), leaf=ENTRY)
        require(data == table, f"{binary}: affine field constants differ")
        offsets.append(address - entry)
    require(check_callers(binary, os_name, isa, entry) == 5, f"{binary}: missing conversion callers")
    return code, tuple(offset for offset, _ in branches), [addr - entry for addr in targets], offsets


def verify_object(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=ENTRY)
    extent = SIZES[isa] + (16 if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + extent]
    relocs = relocs_at(obj, entry, extent, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    if isa == "riscv64":
        labels = {fields[2]: int(fields[0], 16)
                  for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                  if len(fields := line.split()) == 3 and fields[2].startswith(".L")}
        for offset, table in zip(LITERALS[isa], TABLES, strict=True):
            hi, = [sym for loc, kind, sym in relocs if loc == offset and kind == "R_RISCV_PCREL_HI20"]
            lo, = [sym for loc, kind, sym in relocs if loc == offset + 4 and kind == "R_RISCV_PCREL_LO12_I"]
            require(labels[lo] == entry + offset and text[labels[hi]:labels[hi] + len(table)] == table,
                    f"{obj}: literal relocation differs")
            expected_relocs.extend(((offset, "R_RISCV_PCREL_HI20", hi), (offset, "R_RISCV_RELAX", "*ABS*"),
                                    (offset + 4, "R_RISCV_PCREL_LO12_I", lo), (offset + 4, "R_RISCV_RELAX", "*ABS*")))
            pair = int.from_bytes(expected[offset:offset + 8], "little") & 0x000fffff00000fff
            expected = expected[:offset] + pair.to_bytes(8, "little") + expected[offset + 8:]
    if os_name == "macos" and isa == "x86_64":
        anchor = "crypto_secp256k1_mod_sub"
        table_base, _ = BINDER.symbol(obj, nm, leaf=anchor)
        for site, table in zip(LITERALS[isa], TABLES, strict=True):
            start = site + 3
            expected_relocs.append((start, "X86_64_RELOC_SIGNED", anchor))
            addend = raw[start:start + 4]
            loc = table_base + int.from_bytes(addend, "little", signed=True)
            require(loc >= 0 and text[loc:loc + len(table)] == table, f"{obj}: table relocation differs")
            expected = expected[:start] + addend + expected[start + 4:]
    for index, offset in reversed(tuple(enumerate(sites))):
        callee = POW if index == 0 else MUL
        if isa == "riscv64":
            loc = offset + 4 * index
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:offset] + bytes.fromhex("97000000e7800000") + expected[offset + 4:]
        elif isa == "arm64" and os_name == "windows":
            expected_relocs.append((offset, "IMAGE_REL_ARM64_BRANCH26", callee))
            expected = expected[:offset] + bytes.fromhex("00000094") + expected[offset + 4:]
        elif isa == "x86_64" and os_name in ("windows", "macos"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((offset + 1, kind, callee))
            expected = expected[:offset + 1] + bytes(4) + expected[offset + 5:]
    require(sorted(relocs) == sorted(expected_relocs), f"{obj}: unexpected affine conversion call relocations")
    require(raw == expected, f"{obj}: affine conversion bytes differ outside approved relocations")


def model_source(models):
    output = []
    for isa, (namespace, _) in TARGETS.items():
        name = f"Crypto.Secp256k1.PointAffineImage.{namespace}"
        instructions, sites, deltas, constants = models[isa]
        offsets = [sum(map(len, instructions[:i])) for i in range(len(instructions))]
        indices = [offsets.index(loc) for loc in sites]
        output.extend([f"namespace {name}", "", "def instructions : List (Array UInt8) := ["])
        lines = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in instructions]
        output.extend([",\n".join(lines), "]", "", f"def callSites : List Nat := {list(sites)}",
                       f"def callIndices : List Nat := {indices}", f"def literalSites : List Nat := {list(LITERALS[isa])}",
                       f"def powerDelta : Nat := {deltas[0]}", f"def multiplyDelta : Nat := {deltas[1]}",
                       f"def modulusDelta : Nat := {constants[0]}", f"def exponentDelta : Nat := {constants[1]}",
                       "", f"end {name}", ""])
    return "\n".join(output)


def check(build, nm, root, *, generate=None, objdump="llvm-objdump"):
    power = re.sub(r"^def (?:callSites|multiplierOffset) .*\n", "", (root / POWER).read_text(), flags=re.M)
    multiplier = (root / MULTIPLICATION).read_text()
    reports, models = {}, {}
    with TemporaryDirectory() as scratch:
        for isa, (namespace, _) in TARGETS.items():
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                for accelerated in ((False,) if isa == "riscv64" else (False, True)):
                    target = f"{os_name}-{isa}"
                    directory = build / target
                    if accelerated:
                        target += "-sha"
                    archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                    archive_bytes = archive.read_bytes()
                    expected = (
                        "sha256x.o" if accelerated else "sha256.o",
                        "keccak.o", "hmac.o", "aes.o", "secp256k1.o", "chacha20.o",
                        "x25519.o", "p256.o", "sha512.o", "ed25519.o",
                        "bls12381x.o" if accelerated and isa == "x86_64" else "bls12381.o",
                    )
                    children = tuple(source_bytes(src, namespace) for src in (power, multiplier))
                    member = "secp256k1.o"
                    obj = directory / member
                    member_bytes = obj.read_bytes()
                    require(archive_object(archive_bytes, member, expected_members=expected) == member_bytes, f"{target}: {member} differs")
                    prefix = "_" if os_name == "macos" else ""
                    export = f"{prefix}crypto_secp256k1_public_key"
                    binding = archive_binding(os_name, archive_bytes, member_bytes, export.encode(), member)
                    binary = Path(scratch) / target
                    relink(isa, os_name, archive, binary, export, "ld.lld", "lld-link", "ld64.lld")
                    actual = image_at(binary, os_name, isa, children, nm, objdump)
                    require(models.setdefault(isa, actual) == actual, f"{target}: incompatible {ENTRY} image")
                    verify_object(obj, os_name, isa, actual[0], actual[1], nm, objdump)
                    result = {
                        "archive_member_entry": binding, "archive_sha256": BINDER.sha256(archive_bytes),
                        "object_sha256": BINDER.sha256(member_bytes),
                        "relink_sha256": BINDER.sha256(binary.read_bytes()),
                        "caller_sha256": BINDER.sha256(b"".join(actual[0])),
                        "callee_sha256": [BINDER.sha256(x) for x in children],
                        "call_sites": actual[1], "callee_delta": actual[2],
                        "constant_offsets": actual[3], "relink_calls": 5,
                    }
                    if os_name != "macos":
                        runner = directory / (("runner-sha" if accelerated else "runner") + (".exe" if os_name == "windows" else ""))
                        require(image_at(runner, os_name, isa, children, nm, objdump) == actual,
                                f"{target}: {ENTRY} runner differs")
                        result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                        result["runner_calls"] = 5
                    reports[target] = {ENTRY: result}
    expected = model_source(models)
    if generate is not None:
        generate.write_text(expected, encoding="utf-8")
    else:
        require((root / MODEL).read_text() == expected, "secp256k1 affine conversion image differs from Lean")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    opts = parser.parse_args()
    print(json.dumps(check(opts.build, "llvm-nm", ROOT, generate=opts.generate), sort_keys=True, indent=2))

#!/usr/bin/env python3
"""Bind both 256-bit exponentiation leaves and their Montgomery multiply target."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_modular_add_linked_images import TARGETS, source_bytes
from check_x86_sha256_artifacts import archive_binding
from check_secp256k1_mod_pow_callers import check as check_callers

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"arm64": 216, "x86_64": 224, "riscv64": 194}
SECP_SIZES = {"arm64": 244, "x86_64": 266, "riscv64": 212}
MODEL = "lean/Models/P256ModPowImage.lean"
SECP_MODEL = "lean/Models/Secp256k1ModPowImage.lean"
SECP_MULTIPLICATION = "lean/Models/Ed25519ScalarMulImage.lean"


def width(isa, caller):
    return (SECP_SIZES if caller == "crypto_secp256k1_mod_pow" else SIZES)[isa]


MULTIPLICATION = "lean/Models/P256ModMulImage.lean"


def image_at(binary, os_name, isa, caller, callee, mul_bytes, nm, objdump):
    entry, raw = region(os_name, binary, isa, caller, width(isa, caller), nm)
    code = chunks(binary, entry, raw, isa, objdump)
    target, actual = region(os_name, binary, isa, callee, len(mul_bytes), nm)
    require(actual == mul_bytes, f"{binary}: {callee} differs from the checked image")
    branches = calls(code, entry, isa)
    require(len(branches) == 2 and all(address == target for _, address in branches),
            f"{binary}: the exponentiation does not call its checked multiplier twice")
    if isa == "riscv64":
        elf_executable_bytes(binary, entry + len(raw), 2)
        elf_executable_bytes(binary, target + len(actual), 2)
    if caller == "crypto_secp256k1_mod_pow":
        require(check_callers(binary, os_name, isa, entry) == 4, f"{binary}: missing exponentiation callers")
    return code, tuple(offset for offset, _ in branches), target - entry


def riscv_local_branches(obj, nm, code, entry, sites, relocs):
    symbols = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2].startswith(".Ltmp"):
            symbols[fields[2]] = int(fields[0], 16)

    def unrelaxed(linked_offset):
        return linked_offset + 4 * sum(site < linked_offset for site in sites)

    branches = []
    address = 0
    rewritten = []
    for instruction in code:
        word = int.from_bytes(instruction, "little")
        if len(instruction) == 4 and word & 0x7f == 0x63:
            immediate = ((word >> 31) << 12) | (((word >> 7) & 1) << 11)
            immediate |= (((word >> 25) & 0x3f) << 5) | (((word >> 8) & 15) << 1)
            target = address + signed(immediate, 13)
            where = unrelaxed(address)
            expected = [(offset, kind, label) for offset, kind, label in relocs
                        if offset == where and kind == "R_RISCV_BRANCH"]
            require(len(expected) == 1 and symbols.get(expected[0][2]) == entry + unrelaxed(target),
                    f"{obj}: branch relocation has a different destination")
            branches.append(expected[0])
            rewritten.append((word & ~0xfe000f80).to_bytes(4, "little"))
        else:
            rewritten.append(instruction)
        address += len(instruction)
    require(len(branches) == 2, f"{obj}: expected a public-bit branch and a loop branch")
    return b"".join(rewritten), branches


def verify_object(obj, os_name, isa, caller, callee, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=caller)
    extent = width(isa, caller) + (8 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + extent]
    relocs = relocs_at(obj, entry, extent, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    if isa == "riscv64":
        expected, expected_relocs = riscv_local_branches(obj, nm, code, entry, sites, relocs)
    for index, offset in reversed(tuple(enumerate(sites))):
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
    require(sorted(relocs) == sorted(expected_relocs), f"{obj}: unexpected exponentiation call relocations")
    require(raw == expected, f"{obj}: exponentiation bytes differ outside approved relocations")


def model_source(models, curve):
    output = []
    for isa, (namespace, _) in TARGETS.items():
        name = f"Crypto.{curve}.ModPow.{namespace}"
        instructions, sites, delta = models[isa]
        output.extend([f"namespace {name}", "", f"def multiplierOffset : Nat := {delta}",
                       f"def callSites : List Nat := [{sites[0]}, {sites[1]}]",
                       "def instructions : List (Array UInt8) := ["])
        lines = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in instructions]
        output.extend([",\n".join(lines), "]", "", f"end {name}", ""])
    return "\n".join(output)


def check(build, nm, root, *, generate=None, objdump="llvm-objdump"):
    multipliers = {family: (root / path).read_text() for family, path in
                   (("p256", MULTIPLICATION), ("secp256k1", SECP_MULTIPLICATION))}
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
                    for family in (("secp256k1",) if accelerated else ("p256", "secp256k1")):
                        mul_bytes = source_bytes(multipliers[family], namespace)
                        caller, callee = (f"crypto_{family}_mod_{op}" for op in ("pow", "mul"))
                        member = f"{family}.o"
                        obj = directory / member
                        member_bytes = obj.read_bytes()
                        require(archive_object(archive_bytes, member, expected_members=expected) == member_bytes, f"{target}: {member} differs")
                        prefix = "_" if os_name == "macos" else ""
                        export = f"{prefix}crypto_{family}_public_key"
                        binding = archive_binding(os_name, archive_bytes, member_bytes, export.encode(), member)
                        binary = Path(scratch) / f"{target}-{family}"
                        relink(isa, os_name, archive, binary, export, "ld.lld", "lld-link", "ld64.lld")
                        actual = image_at(binary, os_name, isa, caller, callee, mul_bytes, nm, objdump)
                        require(models.setdefault(family, {}).setdefault(isa, actual) == actual, f"{target}: incompatible {caller} image")
                        verify_object(obj, os_name, isa, caller, callee, actual[0], actual[1], nm, objdump)
                        result = {
                            "archive_member_entry": binding, "archive_sha256": BINDER.sha256(archive_bytes),
                            "object_sha256": BINDER.sha256(member_bytes),
                            "relink_sha256": BINDER.sha256(binary.read_bytes()),
                            "caller_sha256": BINDER.sha256(b"".join(actual[0])),
                            "callee_sha256": BINDER.sha256(mul_bytes),
                            "call_sites": actual[1], "callee_delta": actual[2],
                        }
                        if os_name != "macos":
                            runner = directory / (("runner-sha" if accelerated else "runner") + (".exe" if os_name == "windows" else ""))
                            require(image_at(runner, os_name, isa, caller, callee, mul_bytes, nm, objdump) == actual,
                                    f"{target}: {caller} runner differs")
                            result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                        if family == "secp256k1":
                            result["relink_calls"] = 4
                            if os_name != "macos":
                                result["runner_calls"] = 4
                        reports.setdefault(target, {})[caller] = result
    require((root / MODEL).read_text() == model_source(models["p256"], "P256"),
            "P-256 exponentiation image differs from Lean")
    expected = model_source(models["secp256k1"], "Secp256k1")
    if generate is not None:
        generate.write_text(expected, encoding="utf-8")
    else:
        require((root / SECP_MODEL).read_text() == expected, "secp256k1 exponentiation image differs from Lean")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    opts = parser.parse_args()
    print(json.dumps(check(opts.build, "llvm-nm", ROOT, generate=opts.generate), sort_keys=True, indent=2))

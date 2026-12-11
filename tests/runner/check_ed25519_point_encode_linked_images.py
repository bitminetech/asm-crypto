#!/usr/bin/env python3
"""Bind the Ed25519 encoder, its inverse exponent and its linked child images."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_ed25519_fe_freeze_linked_images import check as check_freeze
from check_ed25519_fe_pow_linked_images import check as check_power, call_targets
from check_ed25519_public_key_linked_images import constant_address
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import loaded_code, symbol
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
MODEL = "lean/Models/Ed25519PointEncodeImage.lean"
MEMBER = "ed25519.o"
ENCODE = "crypto_ed25519_point_encode"
POWER = "crypto_ed25519_fe_pow"
MUL = "crypto_ed25519_fe_mul"
FREEZE = "crypto_ed25519_fe_freeze"
EXPORT = "crypto_ed25519_public_key"
EXPONENT = (2**255 - 21).to_bytes(32, "little")

LAYOUT = {
    "arm64": ("ARM64", 183, 0xA8, 0x2C),
    "x86_64": ("X86_64", 62, 0xA1, 0x18),
    "riscv64": ("RISCV64", 243, 0x9C, 0x24),
}


def capture(path, system, isa, nm, objdump):
    _, machine, size, exponent_site = LAYOUT[isa]
    if system == "linux":
        entry, raw = loaded_code(path, machine, size, nm, leaf=ENCODE)
    else:
        entry, _ = symbol(path, nm, leaf=ENCODE)
        raw = code_at(path, system, isa, entry, size, ENCODE)
    instructions = chunks(path, entry, raw, isa, objdump)
    power, mul, freeze = [symbol(path, nm, leaf=name)[0] for name in (POWER, MUL, FREEZE)]
    require(call_targets(isa, entry, instructions) == [power, mul, mul, freeze, freeze],
            f"{path}: point encoding has an unexpected call target")
    exponent = constant_address(isa, entry, raw, exponent_site)
    literal = code_at(path, system, isa, exponent, len(EXPONENT), ENCODE)
    require(literal == EXPONENT, f"{path}: point encoding inverse exponent differs")
    suffix = code_at(path, system, isa, entry + size, 2, ENCODE) if isa == "riscv64" else b""
    return instructions, suffix, power - entry, mul - entry, freeze - entry, exponent - entry


def render(images):
    result = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.Ed25519.PointEncode", ""]
    for isa, (namespace, _, _, _) in LAYOUT.items():
        instructions, suffix, power, mul, freeze, exponent = images[isa]
        result.extend([f"namespace {namespace}", ""])
        for name, offset in (("power", power), ("multiply", mul), ("freeze", freeze), ("exponent", exponent)):
            result.append(f"def {name}Offset : Nat := {offset}")
        result.extend(["", "def instructions : List (Array UInt8) := ["])
        result.extend([",\n".join("  #[" + ", ".join(f"{b:#04x}" for b in op) + "]" for op in instructions), "]", ""])
        if suffix:
            result.extend([f"def fetchSuffix : BitVec 16 := 0x{int.from_bytes(suffix, 'little'):04x}#16", ""])
        result.extend([f"end {namespace}", ""])
    return "\n".join([*result, "end Crypto.Ed25519.PointEncode", ""])


def linux_images(build, nm, objdump):
    return {
        isa: capture(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump)
        for isa in LAYOUT
    }


def check(build, nm, root=ROOT, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / MODEL).read_text() == render(images), "Ed25519 encoder image differs from Lean")
    child_power = check_power(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    child_freeze = check_freeze(build, nm, root)
    evidence = {}
    with TemporaryDirectory(prefix="asm-ed25519-point-encode-") as work:
        for isa in LAYOUT:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                member = (directory / MEMBER).read_bytes()
                export = ("_" if system == "macos" else "") + EXPORT
                variants = ("",) if isa == "riscv64" else ("", "-sha")
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    binding = archive_binding(system, archive.read_bytes(), member, export.encode(), MEMBER)
                    probe = Path(work) / profile
                    relink(isa, system, archive, probe, export, lld, lld_link, ld64)
                    captured = capture(probe, system, isa, nm, objdump)
                    require(captured == images[isa], f"{profile}: encoder image differs")
                    instructions, suffix, power, mul, freeze, exponent = captured
                    record = {
                        "archive_entry": binding,
                        "archive_sha256": sha256(archive.read_bytes()),
                        "object_sha256": sha256(member),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "instructions_sha256": sha256(b"".join(instructions) + suffix),
                        "power_offset": power, "multiply_offset": mul,
                        "freeze_offset": freeze, "exponent_offset": exponent,
                        "exponent_sha256": sha256(EXPONENT),
                        "child_power": child_power[profile],
                        "child_freeze": child_freeze[profile],
                    }
                    if system != "macos":
                        extension = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{extension}"
                        require(capture(runner, system, isa, nm, objdump) == captured,
                                f"{profile}: runner differs from the checked image")
                        record["runner_sha256"] = sha256(runner.read_bytes())
                    evidence[profile] = record
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        print(render(linux_images(args.build, "llvm-nm", "llvm-objdump")), end="")
    else:
        print(json.dumps(check(args.build, "llvm-nm"), indent=2, sort_keys=True))

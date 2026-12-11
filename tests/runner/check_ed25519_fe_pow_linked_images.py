#!/usr/bin/env python3
"""Bind the linked Ed25519 field exponentiation and multiplication images."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_kzg_fr_mul_linked_images import signed
from check_x25519_add_linked_images import archive_binding, loaded_code, symbol

ROOT = Path(__file__).resolve().parents[2]
MODEL = "lean/Models/Ed25519FePowImage.lean"
MEMBER = "ed25519.o"
POWER = "crypto_ed25519_fe_pow"
MUL = "crypto_ed25519_fe_mul"
EXPORT = "crypto_ed25519_public_key"
LAYOUT = {
    "arm64": ("ARM64", 183, 0xC8, 0x260),
    "x86_64": ("X86_64", 62, 0x100, 0x22A),
    "riscv64": ("RISCV64", 243, 0xC2, 0x29C),
}


def call_targets(isa, addr, instructions):
    targets = []
    for chunk in instructions:
        word = int.from_bytes(chunk, "little")
        if isa == "x86_64" and len(chunk) == 5 and chunk[0] == 0xE8:
            targets.append(addr + 5 + signed(word >> 8, 32))
        if isa == "arm64" and word >> 26 == 0b100101:
            targets.append(addr + 4 * signed(word & ((1 << 26) - 1), 26))
        if isa == "riscv64" and len(chunk) == 4 and word & 0xFFF == 0x0EF:
            displacement = ((word >> 31) << 20) | (((word >> 21) & 0x3FF) << 1)
            displacement |= (word & 0xFF000) | (((word >> 20) & 1) << 11) | (((word >> 12) & 0xFF) << 12)
            targets.append(addr + signed(displacement, 21))
        addr += len(chunk)
    return targets


def capture(path, system, isa, nm, objdump):
    _, machine, power_size, mul_size = LAYOUT[isa]
    captured = []
    for entry, size in [(POWER, power_size), (MUL, mul_size)]:
        if system == "linux":
            address, raw = loaded_code(path, machine, size, nm, leaf=entry)
        else:
            address, _ = symbol(path, nm, leaf=entry)
            raw = code_at(path, system, isa, address, size, entry)
        suffix = code_at(path, system, isa, address + size, 2, entry) if isa == "riscv64" else b""
        captured.append((address, chunks(path, address, raw, isa, objdump), suffix))
    (power, instructions, power_suffix), (multiplier, mul, mul_suffix) = captured
    require(call_targets(isa, power, instructions) == [multiplier, multiplier],
            f"{path}: exponentiation does not call the checked multiplier twice")
    return multiplier - power, instructions, mul, power_suffix, mul_suffix


def image_text(images):
    result = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.Ed25519.FePow", ""]
    for isa, (namespace, _, _, _) in LAYOUT.items():
        offset, power, mul, power_suffix, mul_suffix = images[isa]
        result.extend([f"namespace {namespace}", "", f"def multiplierOffset : Nat := {offset}", ""])
        for name, image in (("instructions", power), ("multiplierInstructions", mul)):
            result.append(f"def {name} : List (Array UInt8) := [")
            encoded = ["  #[" + ", ".join(f"{byte:#04x}" for byte in chunk) + "]" for chunk in image]
            result.extend([",\n".join(encoded), "]", ""])
        if isa == "riscv64":
            result.extend([
                f"def fetchSuffix : BitVec 16 := 0x{int.from_bytes(power_suffix, 'little'):04x}#16",
                f"def multiplierFetchSuffix : BitVec 16 := 0x{int.from_bytes(mul_suffix, 'little'):04x}#16",
                "",
            ])
        result.extend([f"end {namespace}", ""])
    return "\n".join([*result, "end Crypto.Ed25519.FePow", ""])


def linux_images(build, nm, objdump):
    return {isa: capture(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump) for isa in LAYOUT}


def check(build, nm, root=ROOT, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / MODEL).read_text() == image_text(images), "Ed25519 exponentiation image differs from Lean")
    receipts = {}
    with TemporaryDirectory(prefix="asm-ed25519-fe-pow-") as work:
        for isa in LAYOUT:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                member = (directory / MEMBER).read_bytes()
                export = "_" + EXPORT if system == "macos" else EXPORT
                variants = ("",) if isa == "riscv64" else ("", "-sha")
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    archive_bytes = archive.read_bytes()
                    binding = archive_binding(system, archive_bytes, member, export.encode(), MEMBER)
                    probe = Path(work) / profile
                    relink(isa, system, archive, probe, export, lld, lld_link, ld64)
                    images_seen = capture(probe, system, isa, nm, objdump)
                    require(images_seen == images[isa],
                            f"{profile}: exponentiation or multiplier image differs")
                    offset, power, mul, power_suffix, mul_suffix = images_seen
                    record = {
                        "archive_entry": binding,
                        "archive_sha256": sha256(archive_bytes),
                        "object_sha256": sha256(member),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "multiplier_offset": offset,
                        "instructions_sha256": sha256(b"".join(power) + power_suffix),
                        "multiplier_sha256": sha256(b"".join(mul) + mul_suffix),
                    }
                    if system != "macos":
                        extension = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{extension}"
                        require(capture(runner, system, isa, nm, objdump) == images_seen,
                                f"{profile}: runner differs from the checked image")
                        record["runner_sha256"] = sha256(runner.read_bytes())
                    receipts[profile] = record
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        print(image_text(linux_images(args.build, "llvm-nm", "llvm-objdump")), end="")
    else:
        print(json.dumps(check(args.build, "llvm-nm"), indent=2, sort_keys=True))

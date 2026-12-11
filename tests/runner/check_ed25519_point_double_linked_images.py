#!/usr/bin/env python3
"""Bind the Ed25519 doubling caller and its three verified field children."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_ed25519_fe_add_linked_images import check as check_add
from check_ed25519_fe_mul_linked_images import check as check_mul
from check_ed25519_fe_pow_linked_images import call_targets
from check_ed25519_fe_sub_linked_images import check as check_sub
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
MODEL = "lean/Models/Ed25519PointDoubleImage.lean"
MEMBER = "ed25519.o"
DOUBLE = "crypto_ed25519_point_double"
EXPORT = "crypto_ed25519_public_key"
FIELDS = ("mul", "add", "sub")
CALLS = ("mul", "mul", "mul", "add", "add", "add", "mul", "sub", "sub", "add",
         "mul", "mul", "mul", "mul")
LAYOUT = {
    "arm64": ("ARM64", 0x188),
    "x86_64": ("X86_64", 0x21E),
    "riscv64": ("RISCV64", 0x12E),
}


def capture(path, system, isa, nm, objdump):
    _, size = LAYOUT[isa]
    entry, _ = symbol(path, nm, leaf=DOUBLE)
    raw = code_at(path, system, isa, entry, size, DOUBLE)
    instructions = chunks(path, entry, raw, isa, objdump)
    targets = {name: symbol(path, nm, leaf=f"crypto_ed25519_fe_{name}")[0] for name in FIELDS}
    require(call_targets(isa, entry, instructions) == [targets[name] for name in CALLS],
            f"{path}: unexpected field calls in {DOUBLE}")
    suffix = code_at(path, system, isa, entry + size, 2, DOUBLE) if isa == "riscv64" else b""
    return instructions, suffix, {name: address - entry for name, address in targets.items()}


def render(images):
    lines = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.Ed25519.PointDouble", ""]
    for isa, (namespace, _) in LAYOUT.items():
        instructions, suffix, offsets = images[isa]
        lines.extend([f"namespace {namespace}", ""])
        for field in FIELDS:
            lines.append(f"def {field}Offset : Nat := {offsets[field]}")
        lines.extend(["", "def instructions : List (Array UInt8) := ["])
        lines.extend([",\n".join("  #[" + ", ".join(f"{b:#04x}" for b in op) + "]"
                                 for op in instructions), "]", ""])
        if suffix:
            lines.extend([f"def fetchSuffix : BitVec 16 := 0x{int.from_bytes(suffix, 'little'):04x}#16", ""])
        lines.extend([f"end {namespace}", ""])
    return "\n".join([*lines, "end Crypto.Ed25519.PointDouble", ""])


def linux_images(build, nm, objdump):
    return {isa: capture(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump)
            for isa in LAYOUT}


def check(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / MODEL).read_text() == render(images), "Ed25519 doubling image differs from Lean")
    children = {"mul": check_mul(build, nm, root, objdump, ld64),
                "add": check_add(build, nm, root), "sub": check_sub(build, nm, root)}
    evidence = {}
    with TemporaryDirectory(prefix="asm-ed25519-point-double-") as work:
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
                    require(captured == images[isa], f"{profile}: doubling image differs")
                    instructions, suffix, offsets = captured
                    record = {
                        "archive_entry": binding,
                        "archive_sha256": sha256(archive.read_bytes()),
                        "object_sha256": sha256(member),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "instructions_sha256": sha256(b"".join(instructions) + suffix),
                        "field_offsets": offsets,
                        "children": {field: children[field][profile] for field in FIELDS},
                    }
                    if system != "macos":
                        extension = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{extension}"
                        require(capture(runner, system, isa, nm, objdump) == captured,
                                f"{profile}: runner differs from the checked doubling image")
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
        print(json.dumps(check(args.build), indent=2, sort_keys=True))

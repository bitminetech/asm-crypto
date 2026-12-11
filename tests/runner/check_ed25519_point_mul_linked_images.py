#!/usr/bin/env python3
"""Bind Ed25519 scalar multiplication and its two verified linked point callees."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_ed25519_fe_pow_linked_images import call_targets
from check_ed25519_point_add_linked_images import capture as capture_add, check as check_add
from check_ed25519_point_double_linked_images import capture as capture_double, check as check_double
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
MODEL = "lean/Models/Ed25519PointMulImage.lean"
MEMBER = "ed25519.o"
POINT_MUL = "crypto_ed25519_point_mul"
EXPORT = "crypto_ed25519_public_key"
CALLS = ("double", "add")
LAYOUT = {
    "arm64": ("ARM64", 0x1BC),
    "x86_64": ("X86_64", 0x276),
    "riscv64": ("RISCV64", 0x17E),
}


def capture(path, system, isa, nm, objdump):
    _, size = LAYOUT[isa]
    entry, _ = symbol(path, nm, leaf=POINT_MUL)
    raw = code_at(path, system, isa, entry, size, POINT_MUL)
    instructions = chunks(path, entry, raw, isa, objdump)
    targets = {name: symbol(path, nm, leaf=f"crypto_ed25519_point_{name}")[0] for name in CALLS}
    require(call_targets(isa, entry, instructions) == [targets[name] for name in CALLS],
            f"{path}: unexpected point calls in {POINT_MUL}")
    suffix = code_at(path, system, isa, entry + size, 2, POINT_MUL) if isa == "riscv64" else b""
    return instructions, suffix, {name: address - entry for name, address in targets.items()}


def render(images):
    lines = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.Ed25519.PointMul", ""]
    for isa, (namespace, _) in LAYOUT.items():
        instructions, suffix, offsets = images[isa]
        lines.extend([f"namespace {namespace}", ""])
        for callee in CALLS:
            lines.append(f"def {callee}Offset : Nat := {offsets[callee]}")
        lines.extend(["", "def instructions : List (Array UInt8) := ["])
        lines.extend([",\n".join("  #[" + ", ".join(f"{b:#04x}" for b in op) + "]"
                                 for op in instructions), "]", ""])
        if suffix:
            lines.extend([f"def fetchSuffix : BitVec 16 := 0x{int.from_bytes(suffix, 'little'):04x}#16", ""])
        lines.extend([f"end {namespace}", ""])
    return "\n".join([*lines, "end Crypto.Ed25519.PointMul", ""])


def linux_images(build, nm, objdump):
    return {isa: capture(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump)
            for isa in LAYOUT}


def check(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / MODEL).read_text() == render(images), "Ed25519 point multiplication image differs from Lean")
    child_evidence = {
        "add": check_add(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64),
        "double": check_double(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64),
    }
    evidence = {}
    captures = {"add": capture_add, "double": capture_double}
    with TemporaryDirectory(prefix="asm-ed25519-point-mul-") as work:
        for isa in LAYOUT:
            linux = build / f"linux-{isa}" / "runner"
            children = {name: child(linux, "linux", isa, nm, objdump) for name, child in captures.items()}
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
                    require(captured == images[isa], f"{profile}: point multiplication image differs")
                    for name, child in captures.items():
                        require(child(probe, system, isa, nm, objdump) == children[name],
                                f"{profile}: point {name} image differs")
                    instructions, suffix, offsets = captured
                    record = {
                        "archive_entry": binding,
                        "archive_sha256": sha256(archive.read_bytes()),
                        "object_sha256": sha256(member),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "instructions_sha256": sha256(b"".join(instructions) + suffix),
                        "child_offsets": offsets,
                        "children": {name: claims[profile] for name, claims in child_evidence.items()},
                    }
                    if system != "macos":
                        extension = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{extension}"
                        require(capture(runner, system, isa, nm, objdump) == captured,
                                f"{profile}: runner differs from the checked point multiplication image")
                        for name, child in captures.items():
                            require(child(runner, system, isa, nm, objdump) == children[name],
                                    f"{profile}: runner point {name} image differs")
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

#!/usr/bin/env python3
"""Bind the decoder, its linked field operations, constants and Verify call site."""

import argparse
import json
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_ed25519_fe_add_linked_images import check as check_add
from check_ed25519_fe_freeze_linked_images import check as check_freeze
from check_ed25519_fe_pow_linked_images import call_targets, check as check_pow
from check_ed25519_fe_sub_linked_images import check as check_sub
from check_ed25519_public_key_linked_images import constant_address
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import symbol
from check_x86_sha256_artifacts import archive_binding

ROOT = Path(__file__).resolve().parents[2]
MODEL = "lean/Models/Ed25519PointDecodeImage.lean"
MEMBER = "ed25519.o"
DECODE = "crypto_ed25519_point_decode"
VERIFY = "crypto_ed25519_verify"
CALLS = (
    "mul", "mul", "add", "sub", "mul", "mul", "mul", "mul", "mul", "pow",
    "mul", "mul", "mul", "mul", "freeze", "freeze", "sub", "freeze",
    "mul", "freeze", "sub", "freeze", "mul",
)
P = 2**255 - 19
LITERALS = {
    "coefficient": -121665 * pow(121666, -1, P) % P,
    "exponent": (P - 5) // 8,
    "sqrtMinusOne": pow(2, (P - 1) // 4, P),
}
LAYOUT = {
    "arm64": ("ARM64", 0x2ec, (0x98, 0x114, 0x208), 0x30,
              "e00313aae10300916a030094600000b4a00080d2"),
    "x86_64": ("X86_64", 0x41d, (0xdc, 0x194, 0x312), 0x1d,
               "4889df488d3424e8071100004885c0740ab805000000"),
    "riscv64": ("RISCV64", 0x24c, (0x78, 0xcc, 0x18c), 0x40,
                "22858a85ef00d06419c11545"),
}


def capture(path, system, isa, nm, objdump):
    _, size, literal_sites, verify_site, verify_bytes = LAYOUT[isa]
    entry, _ = symbol(path, nm, leaf=DECODE)
    callers = [int(fields[0], 16) for row in subprocess.check_output([nm, "-n", path], text=True).splitlines()
               if len(fields := row.split()) == 3 and fields[-2] == "T"
               and fields[-1].removeprefix("_") == VERIFY]
    require(len(callers) == 1, f"{path}: expected one public Verify symbol")
    caller, = callers
    verify = code_at(path, system, isa, caller + verify_site, len(verify_bytes) // 2, VERIFY)
    require(verify == bytes.fromhex(verify_bytes),
            f"{path}: Verify decoder arguments or status translation differ")
    targets = call_targets(isa, caller + verify_site, chunks(path, caller + verify_site, verify, isa, objdump))
    require(targets == [entry], f"{path}: Verify does not call the linked decoder there")

    raw = code_at(path, system, isa, entry, size, DECODE)
    instructions = chunks(path, entry, raw, isa, objdump)
    callees = {name: symbol(path, nm, leaf=f"crypto_ed25519_fe_{name}")[0]
               for name in dict.fromkeys(CALLS)}
    require(call_targets(isa, entry, instructions) == [callees[name] for name in CALLS],
            f"{path}: unexpected call targets in {DECODE}")
    offsets = {name: address - entry for name, address in callees.items()}
    for (name, value), site in zip(LITERALS.items(), literal_sites, strict=True):
        address = constant_address(isa, entry, raw, site)
        literal = code_at(path, system, isa, address, 32, DECODE)
        require(literal == value.to_bytes(32, "little"), f"{path}: incorrect decoder {name}")
        offsets[name] = address - entry
    suffix = code_at(path, system, isa, entry + size, 2, DECODE) if isa == "riscv64" else b""
    return instructions, suffix, offsets


def render(images):
    lines = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.Ed25519.PointDecode", ""]
    for isa, (namespace, *_) in LAYOUT.items():
        instructions, suffix, offsets = images[isa]
        lines.extend([f"namespace {namespace}", ""])
        lines.extend(f"def {name}Offset : Nat := {offset}" for name, offset in offsets.items())
        lines.extend(["", "def instructions : List (Array UInt8) := ["])
        lines.extend([",\n".join("  #[" + ", ".join(f"{byte:#04x}" for byte in op) + "]"
                                  for op in instructions), "]", ""])
        if suffix:
            lines.extend([f"def fetchSuffix : BitVec 16 := 0x{int.from_bytes(suffix, 'little'):04x}#16", ""])
        lines.extend([f"end {namespace}", ""])
    return "\n".join([*lines, "end Crypto.Ed25519.PointDecode", ""])


def linux_images(build, nm, objdump):
    return {isa: capture(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump)
            for isa in LAYOUT}


def check(build, nm="llvm-nm", root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / MODEL).read_text() == render(images), "Ed25519 decoder image differs from Lean")
    children = {
        "add": check_add(build, nm, root),
        "sub": check_sub(build, nm, root),
        "freeze": check_freeze(build, nm, root),
        "pow": check_pow(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64),
    }
    evidence = {}
    with TemporaryDirectory(prefix="asm-ed25519-point-decode-") as work:
        for isa in LAYOUT:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                member = (directory / MEMBER).read_bytes()
                export = ("_" if system == "macos" else "") + VERIFY
                variants = ("",) if isa == "riscv64" else ("", "-sha")
                for variant in variants:
                    profile = target + variant
                    archive = directory / f"libasm-crypto{variant}.a"
                    binding = archive_binding(system, archive.read_bytes(), member, export.encode(), MEMBER)
                    probe = Path(work) / profile
                    relink(isa, system, archive, probe, export, lld, lld_link, ld64)
                    captured = capture(probe, system, isa, nm, objdump)
                    require(captured == images[isa], f"{profile}: point decoding image differs")
                    instructions, suffix, offsets = captured
                    record = {
                        "archive_entry": binding,
                        "archive_sha256": sha256(archive.read_bytes()),
                        "object_sha256": sha256(member),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "instructions_sha256": sha256(b"".join(instructions) + suffix),
                        "offsets": offsets,
                        "children": {name: claims[profile] for name, claims in children.items()},
                    }
                    if system != "macos":
                        extension = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{extension}"
                        require(capture(runner, system, isa, nm, objdump) == captured,
                                f"{profile}: runner differs from the checked point decoding image")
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

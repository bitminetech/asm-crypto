#!/usr/bin/env python3
"""Bind BLS secret-key parsing and its scalar modulus to each native archive."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import relink
from check_bls_fp_sub_linked_images import chunks
from check_kzg_fr_inverse_linked_images import code_at
from check_kzg_fr_mul_linked_images import P, signed
from check_x25519_add_linked_images import archive_binding, archive_object, loaded_code, symbol
from check_keccak_linked_images import sha256

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/BlsSecretKeyImage.lean"
MEMBER = "bls12381.o"
ENTRY = "crypto_bls_secret_key"
CALLER = "crypto_bls_sk_to_pk"
LAYOUT = {
    "arm64": ("ARM64", 183, 0x60),
    "x86_64": ("X86_64", 62, 0x6F),
    "riscv64": ("RISCV64", 243, 0x1AA),
}
MODULUS = P.to_bytes(32, "little")


def modulus_address(raw, entry, isa):
    if isa == "x86_64":
        addresses = []
        for offset, opcode in zip((0x27, 0x31, 0x3B, 0x45), ("483b05", "4c1b15", "4c1b15", "4c1b15"), strict=True):
            insn = raw[offset:offset + 7]
            require(insn[:3] == bytes.fromhex(opcode), "BLS scalar comparison instruction differs")
            addresses.append(entry + offset + 7 + int.from_bytes(insn[3:], "little", signed=True))
        require(addresses == [addresses[0] + 8 * i for i in range(4)], "BLS scalar modulus is not contiguous")
        return addresses[0]
    if isa == "arm64":
        offset = 0x24
        word = int.from_bytes(raw[offset:offset + 4], "little")
        require(word & 0x9F00001F == 0x1000000F, "expected ADR x15 to the BLS scalar modulus")
        displacement = ((word >> 5) & 0x7FFFF) << 2 | ((word >> 29) & 3)
        return entry + offset + signed(displacement, 21)
    offset = 0x138
    high = int.from_bytes(raw[offset:offset + 4], "little")
    low = int.from_bytes(raw[offset + 4:offset + 8], "little")
    require(high & 0xFFF == 0xE97 and low & 0xFFFFF == 0xE8E93, "expected AUIPC/ADDI t4 to the BLS scalar modulus")
    return entry + offset + (signed(high >> 12, 20) << 12) + signed(low >> 20, 12)


def inspect(path, system, isa, nm, objdump):
    _, machine, size = LAYOUT[isa]
    if system == "linux":
        entry, raw = loaded_code(path, machine, size, nm, leaf=ENTRY)
    else:
        entry, _ = symbol(path, nm, leaf=ENTRY)
        raw = code_at(path, system, isa, entry, size, ENTRY)
    pool = modulus_address(raw, entry, isa)
    require(code_at(path, system, isa, pool, len(MODULUS), ENTRY) == MODULUS,
            f"{path}: BLS scalar modulus differs")
    return pool - entry, chunks(path, entry, raw, isa, objdump)


def render(images):
    lines = ["import Init.Data.BitVec.Basic", "", "namespace Crypto.BlsSecretKey", ""]
    for isa, (namespace, _, _) in LAYOUT.items():
        pool, instructions = images[isa]
        lines += [f"namespace {namespace}", "", f"def modulusOffset : Int := {pool}",
                  "", "def instructions : List (Array UInt8) := ["]
        encoded = ["  #[" + ", ".join(f"{byte:#04x}" for byte in chunk) + "]" for chunk in instructions]
        lines += [",\n".join(encoded), "]", "", f"end {namespace}", ""]
    return "\n".join([*lines, "end Crypto.BlsSecretKey", ""])


def linux_images(build, nm, objdump):
    return {isa: inspect(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump) for isa in LAYOUT}


def check(build, nm, root=ROOT, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    images = linux_images(build, nm, objdump)
    require((root / IMAGE).read_text() == render(images), "BLS secret key linked instructions or constants differ from Lean")
    receipts = {}
    with TemporaryDirectory(prefix="asm-bls-secret-key-") as scratch:
        for isa in LAYOUT:
            systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                archive = directory / "libasm-crypto.a"
                archive_bytes = archive.read_bytes()
                member = (directory / MEMBER).read_bytes()
                export = "_" + CALLER if system == "macos" else CALLER
                require(archive_object(archive_bytes, MEMBER) == member, f"{target}: key parser archive member differs")
                binding = archive_binding(system, archive_bytes, member, export.encode(), MEMBER)
                probe = Path(scratch) / target
                relink(isa, system, archive, probe, export, lld, lld_link, ld64)
                pool, code = inspect(probe, system, isa, nm, objdump)
                require((pool, code) == images[isa], f"{target}: key parser code or constant placement differs")
                receipts[target] = {
                    "archive_entry": binding,
                    "archive_sha256": sha256(archive_bytes),
                    "object_sha256": sha256(member),
                    "relink_sha256": sha256(probe.read_bytes()),
                    "modulus_offset": pool,
                    "instructions_sha256": sha256(b"".join(code)),
                }
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    if args.render:
        print(render(linux_images(args.build, "llvm-nm", "llvm-objdump")), end="")
    else:
        print(json.dumps(check(args.build, "llvm-nm"), indent=2, sort_keys=True))

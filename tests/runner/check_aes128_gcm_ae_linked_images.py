#!/usr/bin/env python3
"""Bind a GCM wrapper and its native calls to each archived AES object."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_aes128_ctr_linked_images import check as check_ctr
from check_aes128_ghash_linked_images import check as check_ghash
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import relink
from check_hmac_linked_images import read_images
from check_keccak_linked_images import sha256
from check_kzg_fr_inverse_linked_images import code_at
from check_x25519_add_linked_images import archive_binding, archive_object

ROOT = Path(__file__).resolve().parents[2]
MEMBER = "aes.o"
CALLEES = {
    "expand": "crypto_aes128_expand",
    "encrypt": "crypto_aes128_encrypt4",
    "ctr": "crypto_aes128_ctr_xor",
    "ghash": "crypto_aes128_ghash",
}
LAYOUT = {
    "arm64": ("ARM64", 183, (0x18C, 0xFC, 0xA4, 0xF8, 0xD4)),
    "x86_64": ("X86_64", 62, (0x214, 0x167, 0x7E, 0xE8, 0xF5)),
    "riscv64": ("RISCV64", 243, (0x27E, 0x10E, 0x96, 0x1E6, 0x2DA)),
}
OPEN_LAYOUT = {
    "arm64": ("ARM64", 183, (0x1A8, 0xFC, 0xA4, 0xF8, 0xD4)),
    "x86_64": ("X86_64", 62, (0x22D, 0x167, 0x7E, 0xE8, 0xF5)),
    "riscv64": ("RISCV64", 243, (0x2B2, 0x10E, 0x96, 0x1E6, 0x2DA)),
}


@dataclass(frozen=True)
class Wrapper:
    operation: str
    model: str
    symbol: str
    call_order: tuple[str, ...]
    layout: dict

    @property
    def routines(self):
        return {self.operation: (self.symbol, "T"), **{key: (symbol, "t") for key, symbol in CALLEES.items()}}


SEAL = Wrapper("seal", "AES128GCMAE", "crypto_aes128_gcm_ae",
               ("expand", "encrypt", "ctr", "ghash", "ghash", "ghash"), LAYOUT)
OPEN = Wrapper("open", "AES128GCMAD", "crypto_aes128_gcm_ad",
               ("expand", "encrypt", "ghash", "ghash", "ghash", "ctr"), OPEN_LAYOUT)


def linked_symbol(path, name, kind, nm):
    matches = []
    for line in subprocess.check_output([nm, "-an", path], text=True).splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2].removeprefix("_") == name:
            require(parts[1] == kind, f"{path}: incorrect visibility for {name}")
            matches.append(int(parts[0], 16))
    require(len(matches) == 1, f"{path}: missing or ambiguous {name}")
    return matches[0]


def inspect(path, system, isa, nm, objdump, wrapper=SEAL):
    from check_bls_fp_sub_linked_images import chunks

    _, machine, sizes = wrapper.layout[isa]
    routines = wrapper.routines
    if system == "linux":
        ranges = read_images(path, nm, machine, 0, 0, routines)
    else:
        ranges = {}
        for (key, (name, kind)), size in zip(routines.items(), sizes, strict=True):
            address = linked_symbol(path, name, kind, nm)
            ranges[key] = address, code_at(path, system, isa, address, size, name)
    for key, size in zip(routines, sizes, strict=True):
        require(len(ranges[key][1]) == size, f"{path}: unexpected extent for {key}")
    entry, code = ranges[wrapper.operation]
    instructions = chunks(path, entry, code, isa, objdump)
    actual_calls = calls(instructions, entry, isa)
    require(len(actual_calls) == len(wrapper.call_order), f"{path}: unexpected GCM call count")
    for (offset, target), callee in zip(actual_calls, wrapper.call_order, strict=True):
        require(ranges[callee][0] == target, f"{path}: {callee} call at offset {offset:#x} resolves incorrectly")
    return entry, ranges, instructions, [offset for offset, _ in actual_calls]


def render(images, wrapper=SEAL):
    lines = ["import Init.Data.BitVec.Basic", "", f"namespace Crypto.{wrapper.model}", ""]
    for isa, (namespace, _, _) in wrapper.layout.items():
        entry, ranges, instructions, sites = images[isa]
        lines.extend([f"namespace {namespace}", ""])
        for name in CALLEES:
            lines.append(f"def {name}Offset : Nat := {ranges[name][0] - entry:#x}")
        lines.extend([f"def callSites : List Nat := {sites}", "", "def instructions : List (Array UInt8) := ["])
        rows = ["  #[" + ", ".join(f"{byte:#04x}" for byte in insn) + "]" for insn in instructions]
        lines.extend([",\n".join(rows), "]", "", f"end {namespace}", ""])
    return "\n".join([*lines, f"end Crypto.{wrapper.model}", ""])


def check(build, nm, root=ROOT, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", wrapper=SEAL):
    images = {isa: inspect(build / f"linux-{isa}" / "runner", "linux", isa, nm, objdump, wrapper)
              for isa in wrapper.layout}
    require((root / f"lean/Models/{wrapper.model}Image.lean").read_text() == render(images, wrapper), "GCM linked wrapper or call layout differs from Lean")
    ctr = check_ctr(build, nm, root, objdump=objdump, linker=lld)
    ghash = check_ghash(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    receipts = {}
    with TemporaryDirectory() as tmp:
        for isa in wrapper.layout:
            systems = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for system in systems:
                target = f"{system}-{isa}"
                directory = build / target
                archive_path = directory / "libasm-crypto.a"
                archive = archive_path.read_bytes()
                member = (directory / MEMBER).read_bytes()
                export = ("_" if system == "macos" else "") + wrapper.symbol
                require(archive_object(archive, MEMBER) == member, f"{target}: AES archive member differs")
                binding = archive_binding(system, archive, member, export.encode(), MEMBER)
                linked = Path(tmp) / target
                relink(isa, system, archive_path, linked, export, lld, lld_link, ld64)
                base, ranges, instructions, sites = inspect(linked, system, isa, nm, objdump, wrapper)
                initial, expected, expected_insns, expected_sites = images[isa]
                require(instructions == expected_insns and sites == expected_sites, f"{target}: wrapper instructions differ")
                for name, (address, code) in ranges.items():
                    expected_address, expected_code = expected[name]
                    require(address - base == expected_address - initial and code == expected_code,
                            f"{target}: code or link layout differs for {name}")
                receipts[target] = {
                    "archive_entry": binding,
                    "archive_sha256": sha256(archive),
                    "object_sha256": sha256(member),
                    "relink_sha256": sha256(linked.read_bytes()),
                    "calls": sites,
                    "ranges": {name: {"offset": address - base, "size": len(code), "sha256": sha256(code)}
                               for name, (address, code) in ranges.items()},
                    "ctr_artifacts": ctr[target],
                    "ghash_artifacts": ghash[target],
                }
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--open", action="store_true")
    args = parser.parse_args()
    wrapper = OPEN if args.open else SEAL
    if args.render:
        images = {isa: inspect(args.build / f"linux-{isa}" / "runner", "linux", isa,
                               "llvm-nm", "llvm-objdump", wrapper) for isa in wrapper.layout}
        print(render(images, wrapper), end="")
    else:
        print(json.dumps(check(args.build, "llvm-nm", args.root, wrapper=wrapper), indent=2, sort_keys=True))

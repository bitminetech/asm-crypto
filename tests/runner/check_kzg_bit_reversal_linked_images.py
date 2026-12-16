#!/usr/bin/env python3
"""Check the in-place bit reversal leaf against all thirteen built profiles."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp_neg_linked_images import chunks, elf_executable_bytes, relocs_at
import check_x25519_add_linked_images as native
from check_kzg_fr_pow_linked_images import call_target

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "lean/Models/KzgBitReversalImage.lean"
LEAF = "crypto_kzg_bit_reversal"
MEMBER = "bls12381.o"
EXPORT = "crypto_kzg_recover_cells_and_kzg_proofs"
LAYOUT = {"arm64": ("arm64", 183, 104), "x86_64": ("x86", 62, 152), "riscv64": ("riscv", 243, 106)}

# Each field is (source-immediate bit, instruction bit, width).
RELOC_FIELDS = {
    "R_RISCV_BRANCH": (4, 13, ((12, 31, 1), (5, 25, 6), (1, 8, 4), (11, 7, 1))),
    "R_RISCV_RVC_BRANCH": (2, 9, ((8, 12, 1), (3, 10, 2), (6, 5, 2), (1, 3, 2), (5, 2, 1))),
    "R_RISCV_RVC_JUMP": (2, 12, ((11, 12, 1), (4, 11, 1), (8, 9, 2), (10, 8, 1),
                                       (6, 7, 1), (7, 6, 1), (1, 3, 3), (5, 2, 1))),
}


def encode_displacement(op, delta, kind):
    width, bits, fields = RELOC_FIELDS[kind]
    require(delta % 2 == 0 and -(1 << (bits - 1)) <= delta < 1 << (bits - 1),
            f"{kind}: displacement {delta} does not fit")
    require(len(op) == width, f"{kind}: wrong instruction size")
    word = int.from_bytes(op, "little")
    if kind == "R_RISCV_BRANCH":
        require(word & 0x7f == 0x63, f"{kind}: wrong opcode")
    elif kind == "R_RISCV_RVC_JUMP":
        require(word & 0xe003 == 0xa001, f"{kind}: wrong opcode")
    else:
        require(word & 0xe003 in (0xc001, 0xe001), f"{kind}: wrong opcode")
    for source, destination, count in fields:
        mask = (1 << count) - 1
        require((word >> destination) & mask == 0, f"{kind}: pre-relocation immediate is not zero")
        word |= ((delta >> source) & mask) << destination
    return word.to_bytes(width, "little")


def resolve_object(path, isa, entry, operations, nm, objdump, section):
    size = sum(map(len, operations))
    relocations = relocs_at(path, entry, size, section, objdump)
    if isa != "riscv64":
        require(not relocations, f"{path}: unexpected local instruction relocations")
        return b"".join(operations)
    targets = {target for _, _, target in relocations}
    symbols = {}
    rows = subprocess.check_output([nm, "-an", path], text=True).splitlines()
    for row in rows:
        match = re.fullmatch(r"([0-9a-f]+) (\S) (\S+)", row)
        if match and match[3] in targets:
            name = match[3]
            require(match[2] == "t", f"{path}: relocation target {name} must be a local code symbol")
            require(name not in symbols, f"{path}: duplicate local relocation target {name}")
            symbols[name] = int(match[1], 16)
    sites = {}
    off = 0
    for operation in operations:
        sites[off] = operation
        off += len(operation)
    seen = set()
    for off, kind, target in relocations:
        require(kind in RELOC_FIELDS and off in sites and off not in seen,
                f"{path}: unexpected RV instruction relocation at {off:#x}")
        require(target in symbols and symbols[target] - entry in sites,
                f"{path}: relocation must target an instruction in {LEAF}")
        sites[off] = encode_displacement(sites[off], symbols[target] - (entry + off), kind)
        seen.add(off)
    return b"".join(sites.values())


# A dynamic order is saved in the caller's function frame.
CALLERS = {
    "crypto_kzg_fft": (None, 32),
    "crypto_kzg_eval_to_coeff": (4096, 32),
    "crypto_kzg_extended_cells": (8192, 32),
    "crypto_kzg_domain": (4096, 32),
    "crypto_kzg_g1_fft": (None, 144),
    "crypto_kzg_fk20": (128, 144),
    "crypto_kzg_interpolate": (64, 32),
    "crypto_kzg_verify_cell_kzg_proof_batch": (8192, 32),
    "crypto_kzg_recover_cells_and_kzg_proofs": (8192, 32),
}
# FFT forwards its incoming order pointer unchanged to bit reversal.
# These complete prologues load the length through that pointer. The stride
# setup and call target are checked separately below.
FFT_PREFIX = {
    "arm64": bytes.fromhex("fd7bbaa9fd030091f35301a9f55b02a9f76303a9f96b04a9fb7305a9ff0301d1f30300aa340040f9f50302aa760040f9"),
    "x86_64": bytes.fromhex("535541544155415641574883ec584889fb488b2e4989d44c8b29"),
    "riscv64": bytes.fromhex("717186e0a2e4a6e8caeccef0d2f4d6f8dafc5ee162e566e96aed6ef1aa8403b90500b28903ba0600"),
}
DYNAMIC_STACK = {
    "arm64": {"crypto_kzg_g1_fft": 0},
    "x86_64": {"crypto_kzg_g1_fft": 24},
    "riscv64": {"crypto_kzg_g1_fft": 0},
}


def signed(value, bits):
    sign = 1 << (bits - 1)
    return (value ^ sign) - sign


def input_address(read, isa, pc, register):
    if isa == "arm64":
        word = int.from_bytes(read(pc, 4), "little")
        require(word & 0x9f00001f == (0x10000000 | register), "bit reversal input address needs ADR")
        return pc + signed(((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3), 21)
    if isa == "x86_64":
        code = read(pc, 7)
        require(code[:3] == bytes((0x48, 0x8d, 5 | register << 3)), "bit reversal input address needs RIP-relative LEA")
        return pc + 7 + int.from_bytes(code[3:], "little", signed=True)
    upper = int.from_bytes(read(pc, 4), "little")
    lower = int.from_bytes(read(pc + 4, 4), "little")
    require(upper & 0xfff == (register << 7 | 0x17) and
            lower & 0xfffff == (register << 15 | register << 7 | 0x13),
            "bit reversal input address needs AUIPC and ADDI in the same register")
    return pc + signed(upper >> 12, 20) * 4096 + signed(lower >> 20, 12)


def dynamic_order(read, isa, pc, offset):
    if isa == "arm64":
        save = 0xf90003e1 | (offset // 8) << 10
        form = 0x910003e1 | offset << 10
        return read(pc - 12, 8) == save.to_bytes(4, "little") + form.to_bytes(4, "little")
    if isa == "x86_64":
        return read(pc - 17, 10) == bytes((0x48, 0x89, 0x74, 0x24, offset,
                                           0x48, 0x8d, 0x74, 0x24, offset))
    return read(pc - 12, 4) == bytes.fromhex("aee08c00" if offset == 64 else "2ee08a85")


def linked_callers(path, isa, leaf, nm, objdump):
    symbols = {}
    for line in subprocess.check_output([nm, "-nS", path], text=True).splitlines():
        symbol = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) [tT] (.+)", line)
        if symbol and symbol[3] in CALLERS:
            require(symbol[3] not in symbols, f"{path}: duplicate bit reversal caller")
            symbols[symbol[3]] = (int(symbol[1], 16), int(symbol[2], 16))
    require(symbols.keys() == CALLERS.keys(), f"{path}: missing bit reversal caller symbol")
    order_delta, stride_delta, order_register, stride_register, call_size = {
        "arm64": (-8, -4, 1, 2, 4),
        "x86_64": (-14, -7, 6, 2, 5),
        "riscv64": (-16, -8, 11, 12, 4),
    }[isa]
    checked = {}

    def read(address, length):
        return elf_executable_bytes(path, address, length)

    for caller, (order, stride) in CALLERS.items():
        start, size = symbols[caller]
        listing = subprocess.check_output([objdump, "-d", f"--start-address={start}",
                                           f"--stop-address={start + size}", path], text=True)
        sites = re.findall(rf"^\s*([0-9a-f]+):.*<{LEAF}>$", listing, re.MULTILINE)
        require(len(sites) == 1, f"{path}: expected one bit reversal call in {caller}")
        pc = int(sites[0], 16)
        require(call_target(read(pc, call_size), pc, 0, isa) == leaf, f"{path}: incorrect bit reversal target")
        stride_ptr = input_address(read, isa, pc + stride_delta, stride_register)
        require(stride_ptr % 8 == 0 and int.from_bytes(read(stride_ptr, 8), "little") == stride,
                f"{path}: incorrect {caller} stride buffer")
        if caller == "crypto_kzg_fft":
            prefix = FFT_PREFIX[isa]
            require(start + len(prefix) == pc + stride_delta and read(start, len(prefix)) == prefix,
                    f"{path}: FFT order pointer was not forwarded unchanged")
            checked[caller] = {"order_argument": 1, "stride": stride}
        elif order is None:
            offset = DYNAMIC_STACK[isa][caller]
            require(dynamic_order(read, isa, pc, offset), f"{path}: incorrect {caller} order frame slot")
            checked[caller] = {"order_stack_offset": offset, "stride": stride}
        else:
            order_ptr = input_address(read, isa, pc + order_delta, order_register)
            require(order_ptr % 8 == 0 and int.from_bytes(read(order_ptr, 8), "little") == order,
                    f"{path}: incorrect {caller} order buffer")
            checked[caller] = {"order": order, "stride": stride}
    return checked


def verify(build, nm, objdump, lld, lld_link, ld64):
    receipts, images = {}, {}
    with TemporaryDirectory() as directory:
        for isa, (_, machine, size) in LAYOUT.items():
            platforms = (("linux", ""),) if isa == "riscv64" else tuple(
                (os_name, suffix) for os_name in ("linux", "windows", "macos") for suffix in ("", "-sha")
            )
            for os_name, variant in platforms:
                target = f"{os_name}-{isa}{variant}"
                files = build / f"{os_name}-{isa}"
                member = "bls12381x.o" if variant and isa == "x86_64" else MEMBER
                obj, arc = files / member, files / f"libasm-crypto{variant}.a"
                archive, object_bytes = arc.read_bytes(), obj.read_bytes()
                public = "_" + EXPORT if os_name == "macos" else EXPORT
                binding = native.archive_binding(os_name, archive, object_bytes, public.encode(), member)
                section = "__text" if os_name == "macos" else ".text"
                entry, _ = native.symbol(obj, nm, leaf=LEAF)
                text = bytes(native.object_text(objdump, obj, section))
                raw = text[entry:entry + size]
                require(len(raw) == size, f"{target}: incomplete object symbol")
                resolved = resolve_object(obj, isa, entry, chunks(obj, entry, raw, isa, objdump), nm, objdump, section)
                probe = Path(directory) / target
                if os_name == "linux":
                    command = [lld, f"--entry={public}", "-Ttext=0x220000", "-o", probe, arc]
                    reader = lambda p: native.loaded_code(p, machine, size, nm, leaf=LEAF)
                    runner = files / f"runner{variant}"
                elif os_name == "windows":
                    cpu = {"arm64": "arm64", "x86_64": "x64"}[isa]
                    command = [lld_link, f"/machine:{cpu}", f"/entry:{public}", "/subsystem:console",
                               "/nodefaultlib", "/timestamp:0", "/debug:dwarf", f"/out:{probe}", arc]
                    reader = lambda p: native.pe_code(p, isa, size, nm, leaf=LEAF)
                    runner = files / f"runner{variant}.exe"
                else:
                    command = [ld64, "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                               "-no_uuid", "-e", public, "-u", public, "-o", probe, arc]
                    reader = lambda p: native.macho_code(p, isa, size, nm, leaf=LEAF)
                    runner = None
                subprocess.run(command, check=True)
                address, code = reader(probe)
                require(code == resolved, f"{target}: relink does not match resolved object instructions")
                instructions = chunks(probe, address, code, isa, objdump)
                require(images.setdefault(isa, instructions) == instructions,
                        f"{target}: executable instructions differ within ISA")
                tail = {}
                if isa == "riscv64":
                    tail["relink_return_fetch_suffix"] = checked_fetch_suffix(probe, address + size, target)
                callers = linked_callers(probe, isa, address, nm, objdump) if os_name == "linux" else None
                if runner is not None:
                    actual_address, actual = reader(runner)
                    require(actual == code, f"{target}: runner instructions differ from the relink")
                    if callers is not None:
                        require(callers == linked_callers(runner, isa, actual_address, nm, objdump),
                                f"{target}: runner bit reversal callers differ from the relink")
                    if isa == "riscv64":
                        tail["runner_return_fetch_suffix"] = checked_fetch_suffix(runner, actual_address + size, target)
                receipts[target] = {
                    "archive_member_entry": binding, "object_sha256": native.sha256(object_bytes),
                    "archive_sha256": native.sha256(archive), "relink_sha256": native.sha256(probe.read_bytes()),
                    "instruction_sha256": native.sha256(code),
                    **({"runner_sha256": native.sha256(runner.read_bytes())} if runner else {}),
                    **({"production_callers": callers} if callers is not None else {}),
                    **tail,
                }
    return receipts, images


RISCV_FETCH_SUFFIX = bytes.fromhex("0100")


def checked_fetch_suffix(executable, address, target):
    suffix = elf_executable_bytes(executable, address, len(RISCV_FETCH_SUFFIX))
    require(suffix == RISCV_FETCH_SUFFIX, f"{target}: {executable.name} return fetch suffix differs")
    return suffix.hex()


def image_source(images):
    lines = ["namespace Crypto.KzgBitReversal"]
    for isa, (name, _, _) in LAYOUT.items():
        lines += ["", f"def {name}Instructions : List (Array UInt8) := ["]
        raw = ["  #[" + ", ".join(f"0x{b:02x}" for b in operation) + "]" for operation in images[isa]]
        lines.extend(row + "," for row in raw[:-1])
        lines.extend([raw[-1], "]"])
    suffix = ", ".join(f"0x{b:02x}" for b in RISCV_FETCH_SUFFIX)
    return "\n".join(lines + ["", f"def riscvFetchSuffix : Array UInt8 := #[{suffix}]",
                              "", "end Crypto.KzgBitReversal", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld"):
    reports, images = verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / SOURCE).read_text(encoding="utf-8") == image_source(images),
            "bit reversal images differ from the checked Lean source")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    opts = parser.parse_args()
    if opts.derive_image:
        receipts, images = verify(opts.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        opts.derive_image.write_text(image_source(images))
    else:
        receipts = check(opts.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))

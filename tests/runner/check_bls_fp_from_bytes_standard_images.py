#!/usr/bin/env python3
"""Bind BLS12-381 field decoding, its complete constant record and linked Montgomery product."""

import argparse
import json
import struct
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_square_linked_images as square
import check_bls_fp_mul_linked_images as mul
from check_arm64_artifacts import require

BINDER = square.BINDER
LINKED = square.linked
ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_from_bytes_standard"
IMAGE = "lean/Models/BlsFpFromBytesStandardImage.lean"
ACCELERATED_IMAGE = "lean/Models/BlsFpFromBytesStandardAcceleratedImage.lean"
SIZES = {"arm64": 0xD8, "x86_64": 0xDB, "riscv64": 0x2B8}
R2_OFFSET = 104
POOL = mul.CONSTANT + (2**384 % mul.P).to_bytes(48, "little") + (2**768 % mul.P).to_bytes(48, "little")
RV_BRANCH = 0x25C
RV_REJECT = 0x298


def accelerated_arm_object(data, selected):
    expected = (set(mul.CORE_OBJECTS) - {"sha256.o"}) | {"sha256x.o"}
    require(data.startswith(b"!<arch>\n"), "expected static archive")
    offset, members = 8, {}
    while offset < len(data):
        header = mul.chunk(data, offset, 60)
        require(header[58:] == b"`\n", "invalid archive header")
        size = int(header[48:58]); member = mul.chunk(data, offset + 60, size)
        name = header[:16].decode("ascii").strip()
        if name.startswith("#1/"):
            n = int(name[3:]); name = mul.chunk(member, 0, n).rstrip(b"\0").decode("ascii"); member = member[n:]
        if name not in ("/", "//", "/SYM64/", "__.SYMDEF", "__.SYMDEF SORTED"):
            name = name.rstrip("/")
            require(name in expected and name not in members, "unexpected archive member")
            members[name] = member
        offset += 60 + size + size % 2
    require(offset == len(data) and set(members) == expected, "expected each accelerated core object once")
    return members[selected]


def references(code, entry, isa):
    """Resolve the instructions that introduce the modulus and R-squared addresses."""
    hits, fields = [], []
    pc = entry
    for i, insn in enumerate(code):
        if isa == "x86_64":
            field = mul.x86_rip_field(insn)
            if insn[:3] == b"\x48\x8d\x35" and len(insn) == 7:
                field = 3
            if field is not None:
                delta, = struct.unpack_from("<i", insn, field)
                hits.append(pc + len(insn) + delta)
                fields.append(pc - entry + field)
        elif len(insn) == 4:
            word = int.from_bytes(insn, "little")
            if isa == "arm64" and word & 0x9F00001F == 0x1000000F:
                delta = mul.signed(((word >> 5) & 0x7FFFF) * 4 + ((word >> 29) & 3), 21)
                hits.append(pc + delta)
                fields.append(pc - entry)
            elif isa == "riscv64" and word & 0xFFF == 0xE97:
                require(i + 1 < len(code) and len(code[i + 1]) == 4, "Missing RISC-V pool ADDI")
                addi = int.from_bytes(code[i + 1], "little")
                require(addi & 0xFFFFF == 0xE8E93, "Incorrect RISC-V pool ADDI")
                hits.append(pc + mul.signed(word >> 12, 20) * 4096 + mul.signed(addi >> 20, 12))
                fields.append(pc - entry)
        pc += len(insn)
    if isa == "x86_64":
        require(len(hits) == 7 and [a - hits[0] for a in hits] == [0, 8, 16, 24, 32, 40, R2_OFFSET],
                "Incorrect x86-64 modulus or R-squared addressing")
    else:
        require(len(hits) == 1, f"Incorrect {isa} modulus addressing")
    return hits[0], fields


def inspect(path, os_name, isa, product, nm, objdump):
    entry, raw = LINKED.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = mul.chunks(path, entry, raw, isa, objdump)
    child, modulus_delta = product
    address, data = LINKED.region(os_name, path, isa, mul.LEAF, mul.LAYOUT[isa][1], nm)
    require(data == b"".join(child), f"{path}: scalar multiply differs from its checked image")
    pool, _ = references(code, entry, isa)
    require(pool != address + modulus_delta, f"{path}: staged parser must use its own record")
    if os_name == "linux":
        record = mul.elf_executable_bytes(path, pool, len(POOL))
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        record = reader(path, isa, pool, len(POOL), leaf="BLS field record")
    require(record == POOL, f"{path}: modulus or Montgomery constants differ")
    calls = square.calls(code, entry, isa)
    require(len(calls) == 1 and calls[0][1] == address, f"{path}: unexpected decoder call")
    if isa == "riscv64":
        mul.elf_executable_bytes(path, entry + len(raw), 2)
        mul.elf_executable_bytes(path, address + len(data), 2)
    return code, calls[0][0], address - entry, pool - entry


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, call, _, pool_delta = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (4 if isa == "riscv64" else 0)
    contents = bytes(BINDER.object_text(objdump, obj, section))
    raw = contents[entry:entry + size]
    relocations = mul.relocs_at(obj, entry, size, section, objdump)
    linked = bytearray(b"".join(code))
    expected = []
    target = entry + pool_delta
    if isa == "riscv64":
        _, (high,) = references(code, 0, isa)
        symbols = {}
        for row in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
            columns = row.split()
            if len(columns) == 3:
                symbols[columns[2]] = int(columns[0], 16)
        by_kind = {kind: sym for _, kind, sym in relocations}
        high_symbol = by_kind.get("R_RISCV_PCREL_HI20")
        low_symbol = by_kind.get("R_RISCV_PCREL_LO12_I")
        branch_symbol = by_kind.get("R_RISCV_BRANCH")
        target = symbols.get(high_symbol, -1)
        require(symbols.get(low_symbol) == entry + high, f"{obj}: wrong LO12 anchor")
        require(symbols.get(branch_symbol) == entry + RV_REJECT + 4, f"{obj}: wrong rejection branch target")
        expected = [
            (high, "R_RISCV_PCREL_HI20", high_symbol), (high, "R_RISCV_RELAX", "*ABS*"),
            (high+4, "R_RISCV_PCREL_LO12_I", low_symbol), (high+4, "R_RISCV_RELAX", "*ABS*"),
            (RV_BRANCH, "R_RISCV_BRANCH", branch_symbol),
            (call, "R_RISCV_CALL_PLT", mul.LEAF), (call, "R_RISCV_RELAX", "*ABS*"),
        ]
        for offset, mask in ((high, 0xFFF), (high+4, 0xFFFFF), (RV_BRANCH, 0x01FFF07F)):
            word, = struct.unpack_from("<I", linked, offset)
            struct.pack_into("<I", linked, offset, word & mask)
        linked[call:call + 4] = bytes.fromhex("97000000e7800000")
    elif isa == "arm64" and os_name == "windows":
        expected = [(call, "IMAGE_REL_ARM64_BRANCH26", mul.LEAF)]
        linked[call:call + 4] = bytes.fromhex("00000094")
    elif isa == "x86_64" and os_name in ("macos", "windows"):
        kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
        expected.append((call + 1, kind, mul.LEAF))
        linked[call+1:call+5] = bytes(4)
        if os_name == "macos" and any(kind == "X86_64_RELOC_SIGNED" for _, kind, _ in relocations):
            _, fields = references(code, 0, isa)
            export = "_" + mul.EXPORTED
            offsets = [int(symbol_fields[0], 16)
                       for line in subprocess.check_output([nm, "--defined-only", obj], text=True).splitlines()
                       if len(symbol_fields := line.split()) == 3 and symbol_fields[1:] == ["T", export]]
            require(len(offsets) == 1, f"{obj}: missing exported relocation base")
            export_offset = offsets[0]
            for off, delta in zip(fields, (0, 8, 16, 24, 32, 40, R2_OFFSET), strict=True):
                expected.append((off, "X86_64_RELOC_SIGNED", export))
                struct.pack_into("<i", linked, off, target + delta - export_offset)
    require(contents[target:target + len(POOL)] == POOL, f"{obj}: incorrect object field record")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected relocations {relocations}")
    require(raw == linked, f"{obj}: object differs outside checked relocations")


def image_source(models):
    source = ["namespace Crypto.BlsFpFromBytes.Standard"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        if isa not in models:
            continue
        code, site, delta, pool = models[isa]
        source.extend(["", f"def {name}CallOffset : Nat := {site}", f"def {name}MulDelta : Int := {delta}",
                       f"def {name}PoolDelta : Nat := {pool}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in code]
        source.extend([",\n".join(chunks), "]"])
    return "\n".join(source + ["", "end Crypto.BlsFpFromBytes.Standard", ""])


def verify(build, nm, objdump, lld, lld_link, ld64, *, accelerated=False):
    mul.LEAF = "crypto_bls_fp_mul_standard"
    mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)}
    products, product_models = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    if accelerated:
        mul.LAYOUT = {"x86_64": (62, 2099)}
        fast_report, fast_models = mul.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
        products.update(fast_report)
        product_models.update(fast_models)
        mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2099), "riscv64": (243, 2474)}
    report, models = {}, {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            if accelerated and isa == "riscv64":
                continue
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else mul.MEMBER
                obj, archive = directory / member_name, directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + mul.EXPORTED
                require(((accelerated_arm_object(archive_bytes, member_name) if isa == "arm64" else mul.accelerated_object(archive_bytes, member_name)) if accelerated else BINDER.archive_object(archive_bytes, member_name)) == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / target
                LINKED.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, product_models[isa], nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: different linked wrapper")
                code, site, delta, pool = model
                object_provenance(obj, os_name, isa, model, nm, objdump)
                evidence = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_offset": site,
                    "callee_delta": delta,
                    "pool_delta": pool,
                    "pool_sha256": BINDER.sha256(POOL),
                    "fp_mul_code_sha256": BINDER.sha256(b"".join(product_models[isa][0])),
                    "fp_mul_modulus_delta": product_models[isa][1],
                }
                if os_name != "macos":
                    runner = directory / (("runner-sha.exe" if os_name == "windows" else "runner-sha") if accelerated else ("runner.exe" if os_name == "windows" else "runner"))
                    require(inspect(runner, os_name, isa, product_models[isa], nm, objdump) == model,
                            f"{target}: runner differs")
                    evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = evidence
    return report, models, product_models


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", accelerated=False):
    report, models, product_models = verify(build, nm, objdump, lld, lld_link, ld64, accelerated=accelerated)
    source = image_source(models)
    if accelerated:
        source = source.replace("BlsFpFromBytes.Standard", "BlsFpFromBytes.StandardAccelerated")
    require((root / (ACCELERATED_IMAGE if accelerated else IMAGE)).read_text() == source, "Fp parser wrapper model differs")
    # The staged multiplication image is independently checked by its own binder.
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--accelerated", action="store_true")
    args = parser.parse_args()
    if args.generate:
        report, model, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=args.accelerated)
        source = image_source(model)
        if args.accelerated:
            source = source.replace("BlsFpFromBytes.Standard", "BlsFpFromBytes.StandardAccelerated")
        args.generate.write_text(source)
    else:
        report = check(args.build, "llvm-nm", ROOT, accelerated=args.accelerated)
    print(json.dumps(report, indent=2, sort_keys=True))

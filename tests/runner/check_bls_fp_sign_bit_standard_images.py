#!/usr/bin/env python3
"""Bind the BLS12-381 lexicographic sign bit, its normalization and scalar Montgomery product."""

import argparse
import json
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_square_linked_images as square
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_canonical_standard_images as canonical
from check_arm64_artifacts import require

BINDER = square.BINDER
LINKED = square.linked
ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_sign_bit"
IMAGE = "lean/Models/BlsFpSignBitStandardImage.lean"
SIZES = {"arm64": 0xA4, "x86_64": 0x99, "riscv64": 0x150}


def modulus_references(code, entry, isa):
    references = []
    pc = entry
    for index, chunk in enumerate(code):
        if isa == "x86_64":
            if (field := mul.x86_rip_field(chunk)) is not None:
                delta = int.from_bytes(chunk[field:], "little", signed=True)
                references.append((pc - entry + field, pc + len(chunk) + delta))
        elif len(chunk) == 4:
            op = int.from_bytes(chunk, "little")
            if isa == "arm64" and op & 0x9f00001f == 0x10000010:
                immediate = ((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3)
                references.append((pc - entry, pc + mul.signed(immediate, 21)))
            if isa == "riscv64" and op & 0xfff == 0xe97:
                require(index + 1 < len(code) and len(code[index + 1]) == 4,
                        "RV64 sign-bit modulus requires an AUIPC/ADDI pair")
                addi = int.from_bytes(code[index + 1], "little")
                require(addi & 0xfffff == 0xe8e93, "RV64 sign-bit modulus address uses t4")
                delta = mul.signed(op >> 12, 20) * 4096 + mul.signed(addi >> 20, 12)
                references.append((pc - entry, pc + delta))
        pc += len(chunk)
    require(len(references) == (6 if isa == "x86_64" else 1), f"{isa}: missing sign-bit modulus reference")
    require([address - references[0][1] for _, address in references] ==
            (list(range(0, 48, 8)) if isa == "x86_64" else [0]), f"{isa}: unexpected modulus offsets")
    return references


def inspect(path, os_name, isa, canonical_model, product_model, nm, objdump):
    entry, raw = LINKED.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = mul.chunks(path, entry, raw, isa, objdump)
    address, data = LINKED.region(os_name, path, isa, canonical.LEAF, canonical.SIZES[isa], nm)
    require(data == b"".join(canonical_model[0]), f"{path}: normalization differs from its checked image")
    require(canonical.inspect(path, os_name, isa, product_model, nm, objdump) == canonical_model,
            f"{path}: normalization call or constants differ")
    calls = square.calls(code, entry, isa)
    require(len(calls) == 1 and calls[0][1] == address, f"{path}: unexpected sign-bit wrapper call")
    refs = modulus_references(code, entry, isa)
    product, _ = LINKED.region(os_name, path, isa, mul.LEAF, mul.LAYOUT[isa][1], nm)
    pool = refs[0][1]
    if os_name == "linux":
        mul.elf_constant(path, pool)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        mul.section_constant(reader, path, isa, pool)
    if isa == "riscv64":
        mul.elf_executable_bytes(path, entry + len(raw), 2)
    return code, calls[0][0], address - entry, pool - entry


def object_provenance(obj, os_name, isa, code, site, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (4 if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + size]
    relocations = mul.relocs_at(obj, entry, size, section, objdump)
    linked = bytearray(b"".join(code))
    refs = modulus_references(code, 0, isa)
    expected = []
    if isa == "riscv64":
        expected = [(site, "R_RISCV_CALL_PLT", canonical.LEAF), (site, "R_RISCV_RELAX", "*ABS*")]
        address, _ = refs[0]
        linked[address:address + 8] = bytes.fromhex("970e0000938e0e00")
        linked[site:site + 4] = bytes.fromhex("97000000e7800000")
        address += 4
        pair = [(offset, kind, symbol) for offset, kind, symbol in relocations
                if kind in ("R_RISCV_PCREL_HI20", "R_RISCV_PCREL_LO12_I")]
        require([(offset, kind) for offset, kind, _ in pair] ==
                [(address, "R_RISCV_PCREL_HI20"), (address + 4, "R_RISCV_PCREL_LO12_I")],
                f"{obj}: invalid modulus relocations")
        symbols = {row.split()[-1]: int(row.split()[0], 16) for row in
                   subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                   if re.match(r"^[0-9a-f]+ [a-zA-Z] ", row)}
        pool = symbols[pair[0][2]]
        require(symbols[pair[1][2]] == entry + address, f"{obj}: LO12 does not reference the HI20 site")
        require(text[pool:pool + len(mul.CONSTANT)] == mul.CONSTANT, f"{obj}: invalid object modulus")
        expected.extend(pair)
        expected.extend((offset, "R_RISCV_RELAX", "*ABS*") for offset in (address, address + 4))
    elif isa == "arm64" and os_name == "windows":
        expected = [(site, "IMAGE_REL_ARM64_BRANCH26", canonical.LEAF)]
        linked[site:site + 4] = bytes.fromhex("00000094")
    elif isa == "x86_64" and os_name in ("macos", "windows"):
        kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
        expected = [(site + 1, kind, canonical.LEAF)]
        linked[site + 1:site + 5] = bytes(4)
        if os_name == "macos":
            symbol = "_crypto_kzg_recover_cells_and_kzg_proofs"
            symbols = [row.split() for row in subprocess.check_output([nm, "-n", obj], text=True).splitlines()]
            exported = [fields for fields in symbols if len(fields) >= 3 and fields[-2:] == ["T", symbol]]
            require(len(exported) == 1, f"{obj}: missing exported modulus relocation anchor")
            origin = int(exported[0][0], 16)
            pool = text.find(mul.CONSTANT)
            require(pool >= 0, f"{obj}: expected one object modulus")
            for index, (field, _) in enumerate(refs):
                expected.append((field, "X86_64_RELOC_SIGNED", symbol))
                linked[field:field + 4] = (pool - origin + 8 * index).to_bytes(4, "little", signed=True)
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected sign-bit relocations")
    require(raw == linked, f"{obj}: object differs outside checked relocations")


def image_source(models, accelerated):
    source = ["namespace Crypto.BlsFpSignBit.Standard"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, site, delta, pool = models[isa]
        source.extend(["", f"def {name}CallOffset : Nat := {site}", f"def {name}CanonicalDelta : Int := {delta}",
                       f"def {name}ModulusDelta : Int := {pool}", f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in code]
        source.extend([",\n".join(chunks), "]"])
    code, site, delta, pool = accelerated["x86_64"]
    source.extend(["", f"def x86ADXCallOffset : Nat := {site}", f"def x86ADXCanonicalDelta : Int := {delta}",
                   f"def x86ADXModulusDelta : Int := {pool}", "def x86ADXInstructions : List (Array UInt8) := ["])
    source.append(",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]" for insn in code))
    source.append("]")
    return "\n".join(source + ["", "end Crypto.BlsFpSignBit.Standard", ""])


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    parents, canonical_models, product_models = canonical.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=accelerated)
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
                if accelerated and isa == "arm64":
                    names = subprocess.check_output(["ar", "t", str(archive)], text=True).splitlines()
                    names = [name for name in names if name not in ("__.SYMDEF", "__.SYMDEF SORTED")]
                    expected = (set(mul.CORE_OBJECTS) - {"sha256.o"}) | {"sha256x.o"}
                    require(len(names) == len(expected) and set(names) == expected, f"{target}: archive members differ")
                    extracted = subprocess.check_output(["ar", "p", str(archive), member_name])
                else:
                    extracted = mul.accelerated_object(archive_bytes, member_name) if accelerated else BINDER.archive_object(archive_bytes, member_name)
                require(extracted == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / target
                LINKED.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, canonical_models[isa], product_models[isa], nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: different sign-bit wrapper")
                code, site, delta, pool = model
                object_provenance(obj, os_name, isa, code, site, nm, objdump)
                evidence = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_offset": site,
                    "callee_delta": delta,
                    "modulus_delta": pool,
                    "fp_canonical": parents[target],
                }
                if os_name != "macos":
                    runner = directory / (("runner-sha.exe" if accelerated else "runner.exe") if os_name == "windows" else ("runner-sha" if accelerated else "runner"))
                    require(inspect(runner, os_name, isa, canonical_models[isa], product_models[isa], nm, objdump) == model,
                            f"{target}: runner differs")
                    evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = evidence
    return report, models, canonical_models, product_models


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    canonical.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    report, models, _, _ = verify(build, nm, objdump, lld, lld_link, ld64)
    fast_report, fast, _, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
    require(fast["arm64"] == models["arm64"], "ARM accelerated wrapper differs")
    require((root / IMAGE).read_text() == image_source(models, fast), "Fp sign-bit wrapper model differs")
    report.update({key + "-sha": value for key, value in fast_report.items()})
    require(len(report) == 13, "expected all 13 profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        _, fast, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=True)
        args.generate.write_text(image_source(model, fast))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))

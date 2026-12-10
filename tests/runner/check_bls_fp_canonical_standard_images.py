#!/usr/bin/env python3
"""Bind the BLS12-381 normalization wrapper and its scalar Montgomery product."""

import argparse
import json
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp2_square_linked_images as square
import check_bls_fp_mul_linked_images as mul
from check_arm64_artifacts import require

BINDER = square.BINDER
LINKED = square.linked
ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp_canonical_standard"
IMAGE = "lean/Models/BlsFpCanonicalStandardImage.lean"
SIZES = {"arm64": 0x5c, "x86_64": 0x5d, "riscv64": 0x50}


def inspect(path, os_name, isa, product, nm, objdump):
    entry, raw = LINKED.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = mul.chunks(path, entry, raw, isa, objdump)
    child, modulus_delta = product
    address, data = LINKED.region(os_name, path, isa, mul.LEAF, mul.LAYOUT[isa][1], nm)
    require(data == b"".join(child), f"{path}: scalar multiply differs from its checked image")
    pool = address + modulus_delta
    if os_name == "linux":
        mul.elf_constant(path, pool)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        mul.section_constant(reader, path, isa, pool)
    calls = square.calls(code, entry, isa)
    require(len(calls) == 1 and calls[0][1] == address, f"{path}: unexpected wrapper call")
    if isa == "riscv64":
        mul.elf_executable_bytes(path, entry + len(raw), 2)
        mul.elf_executable_bytes(path, address + len(data), 2)
    return code, calls[0][0], address - entry


def object_provenance(obj, os_name, isa, code, site, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (4 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + size]
    relocations = mul.relocs_at(obj, entry, size, section, objdump)
    linked = b"".join(code)
    expected = []
    if isa == "riscv64":
        expected = [(site, "R_RISCV_CALL_PLT", mul.LEAF), (site, "R_RISCV_RELAX", "*ABS*")]
        linked = linked[:site] + bytes.fromhex("97000000e7800000") + linked[site + 4:]
    elif isa == "arm64" and os_name == "windows":
        expected = [(site, "IMAGE_REL_ARM64_BRANCH26", mul.LEAF)]
        linked = linked[:site] + bytes.fromhex("00000094") + linked[site + 4:]
    elif isa == "x86_64" and os_name in ("macos", "windows"):
        kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
        expected = [(site + 1, kind, mul.LEAF)]
        linked = linked[:site + 1] + bytes(4) + linked[site + 5:]
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected call relocation")
    require(raw == linked, f"{obj}: object differs outside checked call relocation")


def image_source(models, accelerated):
    source = ["namespace Crypto.BlsFpCanonical.Standard"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, site, delta = models[isa]
        source.extend(["", f"def {name}CallOffset : Nat := {site}", f"def {name}MulDelta : Int := {delta}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in code]
        source.extend([",\n".join(chunks), "]"])
    code, site, delta = accelerated["x86_64"]
    source.extend(["", f"def x86ADXCallOffset : Nat := {site}", f"def x86ADXMulDelta : Int := {delta}",
                   "def x86ADXInstructions : List (Array UInt8) := ["])
    source.append(",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]" for insn in code))
    source.append("]")
    return "\n".join(source + ["", "end Crypto.BlsFpCanonical.Standard", ""])


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    mul.LEAF = "crypto_bls_fp_mul_standard"
    mul.LAYOUT = {"arm64": (183, 1824), "x86_64": (62, 2207), "riscv64": (243, 2474)}
    products, product_models = mul.verify(build, nm, objdump, lld, lld_link, ld64)
    if accelerated:
        mul.LAYOUT = {"x86_64": (62, 2099)}
        fast_products, fast_models = mul.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
        products.update(fast_products)
        product_models["x86_64"] = fast_models["x86_64"]
        mul.LAYOUT["arm64"] = (183, 1824)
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
                model = inspect(probe, os_name, isa, product_models[isa], nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: different linked wrapper")
                code, site, delta = model
                object_provenance(obj, os_name, isa, code, site, nm, objdump)
                evidence = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_offset": site,
                    "callee_delta": delta,
                    "fp_mul": products[target] if not accelerated or isa == "x86_64" else {"image": "baseline ARM child bytes and modulus verified in this accelerated image"},
                }
                if os_name != "macos":
                    runner = directory / (("runner-sha.exe" if accelerated else "runner.exe") if os_name == "windows" else ("runner-sha" if accelerated else "runner"))
                    require(inspect(runner, os_name, isa, product_models[isa], nm, objdump) == model,
                            f"{target}: runner differs")
                    evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = evidence
    return report, models, product_models


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models, product_models = verify(build, nm, objdump, lld, lld_link, ld64)
    accelerated_report, accelerated, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
    require(accelerated["arm64"] == models["arm64"], "ARM accelerated wrapper differs")
    require((root / IMAGE).read_text() == image_source(models, accelerated), "Fp canonical wrapper model differs")

    report.update({key + "-sha": value for key, value in accelerated_report.items()})
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        _, accelerated, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=True)
        require(accelerated["arm64"] == model["arm64"], "ARM accelerated wrapper differs")
        args.generate.write_text(image_source(model, accelerated))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))

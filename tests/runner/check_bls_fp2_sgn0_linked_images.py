#!/usr/bin/env python3
"""Bind both normalization calls and the parity selection in the BLS12-381 Fp2 sign routine."""

import argparse
import json
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_canonical_standard_images as canonical
from check_arm64_artifacts import require

BINDER = canonical.BINDER
LINKED = canonical.LINKED
MUL = canonical.mul
ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_bls_fp2_sgn0"
IMAGE = "lean/Models/BlsFp2Sgn0Image.lean"
SIZES = {"arm64": 0xAC, "x86_64": 0x8C, "riscv64": 0x7E}


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = LINKED.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = MUL.chunks(path, entry, raw, isa, objdump)
    child, child_bytes = LINKED.region(os_name, path, isa, canonical.LEAF, canonical.SIZES[isa], nm)
    expected, product = parents
    require(child_bytes == b"".join(expected[0]), f"{path}: field normalization image differs")
    require(canonical.inspect(path, os_name, isa, product, nm, objdump) == expected,
            f"{path}: field normalization call or modulus differs")
    calls = canonical.square.calls(code, entry, isa)
    require(len(calls) == 2 and all(target == child for _, target in calls),
            f"{path}: expected two calls to the proved field normalization")
    if isa == "riscv64":
        MUL.elf_executable_bytes(path, entry + len(raw), 2)
    return code, [offset for offset, _ in calls], child - entry


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, sites, _ = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    size = SIZES[isa] + (8 if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + size]
    linked = bytearray(b"".join(code))
    expected = []
    for index, site in reversed(list(enumerate(sites))):
        if isa == "riscv64":
            offset = site + 4 * index
            expected += [(offset, "R_RISCV_CALL_PLT", canonical.LEAF), (offset, "R_RISCV_RELAX", "*ABS*")]
            linked[site:site + 4] = bytes.fromhex("97000000e7800000")
        elif isa == "arm64" and os_name == "windows":
            expected.append((site, "IMAGE_REL_ARM64_BRANCH26", canonical.LEAF))
            linked[site:site + 4] = bytes.fromhex("00000094")
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected.append((site + 1, kind, canonical.LEAF))
            linked[site + 1:site + 5] = bytes(4)
    relocations = MUL.relocs_at(obj, entry, size, section, objdump)
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected coefficient normalization relocations")
    require(raw == bytes(linked), f"{obj}: coefficient normalization bytes differ outside checked call relocations")


def image_source(models, fast):
    source = ["namespace Crypto.BlsFp2Sgn0"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, delta = models[isa]
        source.extend(["", f"def {name}CallOffsets : List Nat := {sites}", f"def {name}CanonicalDelta : Int := {delta}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        chunks = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]" for insn in code]
        source.extend([",\n".join(chunks), "]"])
    code, sites, delta = fast["x86_64"]
    source.extend(["", f"def x86ADXCallOffsets : List Nat := {sites}", f"def x86ADXCanonicalDelta : Int := {delta}", "def x86ADXInstructions : List (Array UInt8) := ["])
    source.append(",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]" for insn in code))
    source.append("]")
    return "\n".join(source + ["", "end Crypto.BlsFp2Sgn0", ""])


def verify(build, nm, objdump, lld, lld_link, ld64, accelerated=False):
    ancestors, canonicals, products = canonical.verify(build, nm, objdump, lld, lld_link, ld64, accelerated=accelerated)
    report, models = {}, {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            if accelerated and isa == "riscv64":
                continue
            parents = canonicals[isa], products[isa]
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else MUL.MEMBER
                obj, archive = directory / member_name, directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, contents = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + MUL.EXPORTED
                if accelerated and isa == "arm64":
                    extracted = subprocess.check_output(["ar", "p", str(archive), member_name])
                else:
                    extracted = MUL.accelerated_object(contents, member_name) if accelerated else BINDER.archive_object(contents, member_name)
                require(extracted == member, f"{target}: archive differs")
                index = BINDER.archive_binding(os_name, contents, member, export.encode(), member_name)
                probe = Path(scratch) / target
                LINKED.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, parents, nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: different coefficient normalization wrapper")
                code, sites, delta = model
                object_provenance(obj, os_name, isa, model, nm, objdump)
                evidence = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(contents),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_offsets": sites,
                    "callee_delta": delta,
                    "fp_canonical": ancestors[target],
                }
                if os_name != "macos":
                    runner = directory / (("runner-sha.exe" if accelerated else "runner.exe") if os_name == "windows" else ("runner-sha" if accelerated else "runner"))
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == model, f"{target}: runner differs")
                    evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = evidence
    return report, models, canonicals, products


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    canonical.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    report, models, _, _ = verify(build, nm, objdump, lld, lld_link, ld64)
    fast_report, fast, _, _ = verify(build, nm, objdump, lld, lld_link, ld64, accelerated=True)
    require(fast["arm64"] == models["arm64"], "ARM accelerated wrapper differs")
    require((root / IMAGE).read_text() == image_source(models, fast), "Fp2 parity wrapper model differs")
    report.update({key + "-sha": value for key, value in fast_report.items()})
    require(len(report) == 13, "expected all 13 profiles")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, models, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        _, fast, _, _ = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=True)
        args.generate.write_text(image_source(models, fast))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))

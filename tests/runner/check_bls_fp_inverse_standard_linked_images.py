#!/usr/bin/env python3
"""Check the linked Fp inverse, fixed exponent, and selected Fp power closure."""

import argparse
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
import check_bls_fp_inverse_linked_images as inverse
import check_bls_fp_pow_standard_linked_images as power
from check_bls_fp_sqrt_standard_linked_images import exponent_reference
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at
from check_kzg_fr_inverse_linked_images import find_local
from generate_riscv64_sail_decode import instruction_chunks

ROOT = Path(__file__).resolve().parents[2]
IMAGE = Path("lean/Models/BlsFpInverseStandardImage.lean")
EXPONENT_SYMBOL = "_crypto_kzg_recover_cells_and_kzg_proofs"


def inspect(path, os_name, isa, power_binding, product_code, product_offset, nm, objdump):
    size = inverse.SIZES[isa]
    entry = find_local(path, inverse.LEAF, nm, size if os_name == "linux" else None)
    code = chunks(path, entry, power.data_at(path, os_name, isa, entry, size), isa, objdump)
    calls = inverse.power_calls(code, entry, isa)
    require(len(calls) == 1, f"{path}: expected one power call")
    call, destination = calls[0]
    child, raw = region(os_name, path, isa, power.LEAF, power.SIZES[isa], nm)
    require(child == destination and BINDER.sha256(raw) == power_binding["code_sha256"],
            f"{path}: inverse does not call the checked power entry")
    # Verify the exact callee and constants loaded alongside the inverse.
    _, sites, delta, one = power.inspect(path, os_name, isa, (product_code, product_offset), nm, objdump)
    require(list(sites) == list(power_binding["call_sites"]) and delta == power_binding["callee_delta"]
            and one == power_binding["one_delta"], f"{path}: power closure differs from its profile")
    product = child + delta
    require(power.data_at(path, os_name, isa, product + product_offset, len(power.mul.CONSTANT))
            == power.mul.CONSTANT, f"{path}: linked multiplication modulus differs")
    if isa == "riscv64":
        elf_executable_bytes(path, product + sum(map(len, product_code)), 2)
    site, exponent = exponent_reference(code, entry, isa)
    require(power.data_at(path, os_name, isa, exponent, len(inverse.EXPONENT)) == inverse.EXPONENT,
            f"{path}: invalid inverse exponent")
    if isa == "riscv64":
        elf_executable_bytes(path, entry + size, 2)
    return code, call, destination - entry, site, exponent - entry


def verify_object(path, os_name, isa, model, nm, objdump):
    code, call, _, site, _ = model
    size = inverse.SIZES[isa]
    start = find_local(path, inverse.LEAF, nm, size if os_name == "linux" else None)
    section = "__text" if os_name == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, path, section))
    raw = text[start:start + size]
    exponent = text.find(inverse.EXPONENT)
    require(exponent >= 0 and exponent == text.rfind(inverse.EXPONENT),
            f"{path}: expected one fixed inverse exponent")
    symbols = power.local_symbols(path, nm)
    expected = []
    patched = bytearray(b"".join(code))
    relocation = {
        ("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
        ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
        ("macos", "x86_64"): "X86_64_RELOC_BRANCH",
        ("linux", "riscv64"): "R_RISCV_CALL_PLT",
    }.get((os_name, isa))
    if relocation:
        expected.append((call + (isa == "x86_64"), relocation, power.LEAF))
        placeholder = {"arm64": bytes.fromhex("00000094"),
                       "x86_64": bytes.fromhex("e800000000"),
                       "riscv64": power.RV_ABSOLUTE_CALL}[isa]
        patched[call:call + len(placeholder)] = placeholder
    else:
        require(inverse.power_calls(chunks(path, start, raw, isa, objdump), start, isa)
                == [(call, find_local(path, power.LEAF, nm))], f"{path}: wrong object power target")
    relocations = relocs_at(path, start, size, section, objdump)
    if isa == "riscv64":
        for offset, kind, address in ((site, "R_RISCV_PCREL_HI20", exponent),
                                      (site + 4, "R_RISCV_PCREL_LO12_I", start + site)):
            matching = [(off, tag, name) for off, tag, name in relocations if off == offset and tag == kind]
            require(len(matching) == 1 and symbols.get(matching[0][2]) == address,
                    f"{path}: invalid inverse literal relocation")
            expected += [matching[0], (offset, "R_RISCV_RELAX", "*ABS*")]
        patched[site:site + 8] = bytes.fromhex("9705000093850500")
    elif os_name == "macos" and isa == "x86_64":
        expected.append((site + 3, "X86_64_RELOC_SIGNED", EXPONENT_SYMBOL))
        struct.pack_into("<i", patched, site + 3, exponent - symbols[EXPONENT_SYMBOL])
    else:
        require(exponent_reference(chunks(path, start, raw, isa, objdump), start, isa)
                == (site, exponent), f"{path}: wrong object exponent")
    require(sorted(relocations) == sorted(expected) and patched == raw,
            f"{path}: inverse object bytes or relocations differ")


def image_source(models):
    lines = ["namespace Crypto.BlsFpInverse.Standard", ""]
    for profile, name in (("arm64", "arm64"), ("x86_64", "x86"),
                          ("x86_64-sha", "x86ADX"), ("riscv64", "riscv")):
        code, call, delta, site, exponent = models[profile]
        lines.extend([f"def {name}CallSite : Nat := {call}", f"def {name}PowDelta : Int := {delta}",
                      f"def {name}ExponentSite : Nat := {site}", f"def {name}ExponentDelta : Nat := {exponent}",
                      f"def {name}Instructions : List (Array UInt8) := ["])
        lines.extend([",\n".join("  #[" + ", ".join(f"0x{x:02x}" for x in row) + "]" for row in code),
                      "]", ""])
    return "\n".join(lines + ["end Crypto.BlsFpInverse.Standard", ""])


def check(build, nm, root, *, generate=False):
    objdump = "llvm-objdump"
    children = power.check(build, nm, root)
    products = {
        profile: instruction_chunks("BlsFpMulStandard", declaration, has_namespace=False)
        for profile, declaration in {
            "arm64": "arm64Instructions", "x86_64": "x86Instructions",
            "x86_64-sha": "x86ADXInstructions", "riscv64": "riscvInstructions",
        }.items()
    }
    offsets = {"arm64": 1824, "x86_64": 2208, "x86_64-sha": 2104, "riscv64": 2480}
    models, reports = {}, {}
    with TemporaryDirectory(prefix="bls-fp-inverse-standard-") as temp:
        for target, child in children.items():
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            fast = target.endswith("-sha")
            profile = "x86_64-sha" if fast and isa == "x86_64" else isa
            folder = build / f"{os_name}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            obj = folder / ("bls12381x.o" if profile == "x86_64-sha" else "bls12381.o")
            link = Path(temp) / target
            exported = ("_" if os_name == "macos" else "") + power.mul.EXPORTED
            relink(isa, os_name, archive, link, exported, "ld.lld", "lld-link", "ld64.lld")
            model = inspect(link, os_name, isa, child, products[profile], offsets[profile], nm, objdump)
            require(models.setdefault(profile, model) == model, f"{target}: inverse differs within profile")
            verify_object(obj, os_name, isa, model, nm, objdump)
            if os_name != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if os_name == "windows" else ""))
                require(inspect(runner, os_name, isa, child, products[profile], offsets[profile], nm, objdump) == model,
                        f"{target}: runner inverse differs from linked image")
            code, call, delta, site, exponent = model
            reports[target] = {
                **{k: v for k, v in child.items() if k in {
                    "archive_member_entry", "archive_sha256", "object_sha256", "runner_sha256"}},
                "relink_sha256": BINDER.sha256(link.read_bytes()),
                "code_sha256": BINDER.sha256(b"".join(code)), "call_site": call, "callee_delta": delta,
                "exponent_site": site, "exponent_delta": exponent,
                "exponent_sha256": BINDER.sha256(inverse.EXPONENT),
                "linked_product_sha256": BINDER.sha256(b"".join(products[profile])), "fp_pow": child,
            }
    path = root / IMAGE
    source = image_source(models)
    if generate:
        path.write_text(source)
    else:
        require(path.read_text() == source, f"{path}: image differs from checked targets")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

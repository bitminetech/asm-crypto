#!/usr/bin/env python3
"""Bind the coset FFT wrapper, both Montgomery factors and all four calls."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_kzg_bit_reversal_linked_images as bit_reversal
import check_kzg_fr_inverse_linked_images as native
import check_kzg_shift_vals_linked_images as shift
import check_kzg_fft_linked_images as fft
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_fp_neg_linked_images import chunks, relocs_at
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgCosetFftImage.lean"
SYMBOL = "crypto_kzg_coset_fft"
CALLEES = (shift.ENTRY, fft.LEAF, fft.LEAF, shift.ENTRY)
LAYOUT = {
    "arm64": ("arm64", 132, (56, 76, 84, 100)),
    "x86_64": ("x86", 103, (41, 58, 65, 83)),
    "riscv64": ("riscv", 120, (52, 64, 70, 86)),
}

POOLS = {
    "arm64": ((52, 2), (96, 2)),
    "x86_64": ((34, 2), (76, 2)),
    "riscv64": ((44, 12), (78, 12)),
}
MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
VALUES = tuple((pow(7, sign, MODULUS) << 256) % MODULUS for sign in (1, -1))


def pool_data(code, entry, isa, read):
    pools = []
    for (site, reg), value in zip(POOLS[isa], VALUES):
        pointer = bit_reversal.input_address(
            lambda address, size: code[address - entry:address - entry + size], isa, entry + site, reg)
        require(pointer % 8 == 0 and read(pointer, 32) == value.to_bytes(32, "little"),
                f"incorrect coset-fft argument buffer at offset {site:#x}")
        pools.append(pointer)
    return tuple(pools)


def provenance(obj, os_name, isa, code, pools, nm, objdump):
    _, size, sites = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (16 if isa == "riscv64" else 0)
    origin = native.find_local(obj, SYMBOL, nm, original_size if os_name == "linux" else None)
    text = bytes(object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated coset-fft instructions")
    relocations = relocs_at(obj, origin, original_size, section, objdump)
    reconstructed = bytearray(code)
    symbols = roots.local_addresses(obj, nm)
    if isa == "riscv64":
        raw_sites = [site + 4 * index for index, site in enumerate(sites)]
        expected = [(raw, kind, target) for raw, callee in zip(raw_sites, CALLEES)
                    for kind, target in (("R_RISCV_CALL_PLT", callee), ("R_RISCV_RELAX", "*ABS*"))]
        for (site, reg), value in zip(POOLS[isa], VALUES):
            raw = site + 4 * sum(call < site for call in sites)
            reloc = {(off, kind): target for off, kind, target in relocations}
            hi = reloc.get((raw, "R_RISCV_PCREL_HI20"))
            lo = reloc.get((raw + 4, "R_RISCV_PCREL_LO12_I"))
            require(hi in symbols and lo in symbols and symbols[lo] == origin + raw,
                    f"{obj}: misplaced coset-fft input relocation")
            address = symbols[hi]
            require(text[address:address + 32] == value.to_bytes(32, "little"),
                    f"{obj}: wrong source coset-fft argument bytes")
            expected.extend(((raw, "R_RISCV_PCREL_HI20", hi), (raw, "R_RISCV_RELAX", "*ABS*"),
                             (raw + 4, "R_RISCV_PCREL_LO12_I", lo), (raw + 4, "R_RISCV_RELAX", "*ABS*")))
            blank = ((reg << 7 | 0x17).to_bytes(4, "little")
                     + (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little"))
            require(original[raw:raw + 8] == blank, f"{obj}: wrong coset-fft input relocation placeholder")
            reconstructed[site:site + 8] = blank
        for raw, site, dest, kind, blank, encoded in (
                (40, 40, 78, "R_RISCV_BRANCH", "63900200", "639f0200"),
                (76, 68, 106, "R_RISCV_RVC_JUMP", "01a0", "19a8")):
            name = reloc.get((raw, kind))
            require(name in symbols and symbols[name] == origin + dest and
                    original[raw:raw + len(bytes.fromhex(blank))] == bytes.fromhex(blank) and
                    code[site:site + len(bytes.fromhex(encoded))] == bytes.fromhex(encoded),
                    f"{obj}: wrong local coset branch relocation")
            expected.append((raw, kind, name))
            reconstructed[site:site + len(bytes.fromhex(encoded))] = bytes.fromhex(blank)
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked_site in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong coset-fft JAL relaxation placeholder")
            reconstructed[linked_site:linked_site + 4] = placeholder
    else:
        expected = []
        kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        for site, callee in zip(sites, CALLEES):
            if kind:
                expected.append((site + int(isa == "x86_64"), kind, callee))
                placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
                require(original[site:site + len(placeholder)] == placeholder,
                        f"{obj}: wrong coset-fft call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(native.call_target(original, origin, site, isa) == native.find_local(obj, callee, nm),
                        f"{obj}: resolved coset-fft call reaches wrong local symbol")
        require(pool_data(original, origin, isa, lambda address, length: text[address:address + length]) ==
                tuple(origin + delta for delta in pools), f"{obj}: coset-fft pool addresses differ")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected coset-fft relocation")
    require(reconstructed == original, f"{obj}: coset-fft image differs outside checked relocations")


def linked(executable, os_name, isa, nm, objdump, shift_receipt, fft_receipt):
    _, size, sites = LAYOUT[isa]
    entry = native.find_local(executable, SYMBOL, nm, size if os_name == "linux" else None)

    def read(address, length):
        return native.code_at(executable, os_name, isa, address, length, SYMBOL)

    code = read(entry, size)
    displacements = []
    for callee, length, digest in (
            (shift.ENTRY, shift.LAYOUT[isa][1], shift_receipt["instruction_sha256"]),
            (fft.LEAF, fft.SIZES[isa], fft_receipt["wrapper_sha256"])):
        address = native.find_local(executable, callee, nm, length if os_name == "linux" else None)
        for site, symbol in zip(sites, CALLEES, strict=True):
            if symbol == callee:
                require(native.call_target(code, entry, site, isa) == address,
                        f"{executable}: coset-fft call at {site} does not reach checked {callee}")
        require(native.digest(read(address, length)) == digest,
                f"{executable}: coset-fft callee {callee} has different instructions")
        displacements.append(address - entry)
    pools = tuple(address - entry for address in pool_data(code, entry, isa, read))
    suffix = read(entry + size, 2) if isa == "riscv64" else b""
    if isa == "riscv64":
        require(suffix == bytes.fromhex("0100"), f"{executable}: coset-fft return fetch suffix differs")
    return code, (chunks(executable, entry, code, isa, objdump), *displacements, pools, suffix)


def image_source(models):
    output = ["namespace Crypto.Kzg.CosetFft"]
    for isa, model in models.items():
        prefix, _, calls = LAYOUT[isa.removesuffix("-sha")]
        if isa.endswith("-sha"):
            prefix += "Sha"
        instructions, shift_delta, fft_delta, pools, suffix = model
        output += ["", f"def {prefix}ShiftDelta : Int := {shift_delta}",
                   f"def {prefix}FftDelta : Int := {fft_delta}",
                   f"def {prefix}ForwardFactor : Int := {pools[0]}",
                   f"def {prefix}InverseFactor : Int := {pools[1]}",
                   *([f"def {prefix}FetchSuffix : Array UInt8 := #[{', '.join(f'0x{byte:02x}' for byte in suffix)}]"] if suffix else []),
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in op) + "]" for op in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.CosetFft", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    fft_receipts = fft.check(build, nm, root)
    shift_receipts = shift.check(build, nm, root)
    require(shift_receipts.keys() == fft_receipts.keys(), "callee profiles differ")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-coset-fft-linked-") as directory:
        for target in shift_receipts:
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            member_name = "bls12381x.o" if variant and isa == "x86_64" else native.MEMBER
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            folder = build / f"{os_name}-{isa}"
            archive = folder / f"libasm-crypto{variant}.a"
            obj = folder / member_name
            source, member = archive.read_bytes(), obj.read_bytes()
            public = "_" + native.PUBLIC if os_name == "macos" else native.PUBLIC
            indexed = archive_binding(os_name, source, member, public.encode(), member_name)
            executable = Path(directory) / target
            subprocess.run(native.link_command(tool, os_name, isa, public, executable, archive), check=True)
            code, model = linked(executable, os_name, isa, nm, objdump, shift_receipts[target], fft_receipts[target])
            profile = isa + variant if isa == "x86_64" else isa
            require(models.setdefault(profile, model) == model, f"{target}: coset-fft executable differs within profile")
            provenance(obj, os_name, isa, code, model[-2], nm, objdump)
            require(all(item["archive_sha256"] == native.digest(source) and
                        item["object_sha256"] == native.digest(member)
                        for item in (shift_receipts[target], fft_receipts[target])),
                    f"{target}: parent and child archive bindings differ")
            evidence = {"archive_member_entry": indexed, "archive_sha256": native.digest(source),
                        "object_sha256": native.digest(member), "instruction_sha256": native.digest(code),
                        "relink_sha256": native.digest(executable.read_bytes()),
                        "callee_fft": fft_receipts[target], "callee_shift": shift_receipts[target],
                        "factor_words": VALUES}
            if isa == "riscv64":
                evidence["return_fetch_suffix"] = model[-1].hex()
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(linked(runner, os_name, isa, nm, objdump, shift_receipts[target], fft_receipts[target])[1] == model,
                        f"{target}: linked runner coset-fft differs")
                evidence["runner_sha256"] = native.digest(runner.read_bytes())
            results[target] = evidence
    return results, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "coset-fft executable image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models = verify(options.build, "llvm-nm", ROOT)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))

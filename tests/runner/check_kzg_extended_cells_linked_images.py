#!/usr/bin/env python3
"""Bind the extended cells, the two loops, five literal loads and four calls."""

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
import check_kzg_fr_to_bytes_linked_images as encode
import check_kzg_fft_linked_images as fft
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_fp_neg_linked_images import chunks, relocs_at
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgExtendedCellsImage.lean"
SYMBOL = "crypto_kzg_extended_cells"
CALLEES = (roots.WRAPPER, fft.LEAF, bit_reversal.LEAF, encode.WRAPPER)
LAYOUT = {
    "arm64": ("arm64", 192, (92, 112, 128, 144)),
    "x86_64": ("x86", 163, (65, 90, 112, 129)),
    "riscv64": ("riscv", 176, (72, 96, 118, 128)),
}

# Instruction sites and integer ABI registers for order, length, stride, FFT length and direction.
POOLS = {
    "arm64": ((88, 0), (120, 1), (124, 2), (100, 1), (108, 3)),
    "x86_64": ((58, 7), (98, 6), (105, 2), (73, 6), (83, 1)),
    "riscv64": ((64, 10), (102, 11), (110, 12), (78, 11), (88, 13)),
}
VALUES = (8192, 8192, 32, 8192, 0)


def pool_data(code, entry, isa, read):
    pools = []
    for (site, reg), value in zip(POOLS[isa], VALUES):
        pointer = bit_reversal.input_address(
            lambda address, size: code[address - entry:address - entry + size], isa, entry + site, reg)
        require(pointer % 8 == 0 and read(pointer, 8) == value.to_bytes(8, "little"),
                f"incorrect extended-cells argument buffer at offset {site:#x}")
        pools.append(pointer)
    return tuple(pools)


def provenance(obj, os_name, isa, code, pools, nm, objdump):
    _, size, sites = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (16 if isa == "riscv64" else 0)
    origin = native.find_local(obj, SYMBOL, nm, original_size if os_name == "linux" else None)
    text = bytes(object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated extended-cells instructions")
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
                    f"{obj}: misplaced extended-cells input relocation")
            address = symbols[hi]
            require(text[address:address + 8] == value.to_bytes(8, "little"),
                    f"{obj}: wrong source extended-cells argument bytes")
            expected.extend(((raw, "R_RISCV_PCREL_HI20", hi), (raw, "R_RISCV_RELAX", "*ABS*"),
                             (raw + 4, "R_RISCV_PCREL_LO12_I", lo), (raw + 4, "R_RISCV_RELAX", "*ABS*")))
            blank = ((reg << 7 | 0x17).to_bytes(4, "little")
                     + (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little"))
            require(original[raw:raw + 8] == blank, f"{obj}: wrong extended-cells input relocation placeholder")
            reconstructed[site:site + 8] = blank
        # The assembler resolves the copy loop directly. The encoder loop spans a relaxed call.
        name = reloc.get((158, "R_RISCV_BRANCH"))
        require(name in symbols and symbols[name] == origin + 136 and
                original[158:162] == bytes.fromhex("63100a00") and code[142:146] == bytes.fromhex("e3170afe"),
                f"{obj}: wrong encoder loop branch relocation")
        expected.append((158, "R_RISCV_BRANCH", name))
        reconstructed[142:146] = original[158:162]
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked_site in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong extended-cells JAL relaxation placeholder")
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
                        f"{obj}: wrong extended-cells call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(native.call_target(original, origin, site, isa) == native.find_local(obj, callee, nm),
                        f"{obj}: resolved extended-cells call reaches wrong local symbol")
        if (os_name, isa) == ("macos", "x86_64"):
            anchors = ("_crypto_kzg_recover_cells_and_kzg_proofs", bit_reversal.LEAF, bit_reversal.LEAF,
                       bit_reversal.LEAF, roots.WRAPPER)
            for (site, _), delta, anchor, value in zip(POOLS[isa], pools, anchors, VALUES):
                pos = site + 3
                expected.append((pos, "X86_64_RELOC_SIGNED", anchor))
                addend = int.from_bytes(original[pos:pos + 4], "little", signed=True)
                address = symbols[anchor] + addend
                require(address == origin + delta and text[address:address + 8] == value.to_bytes(8, "little"),
                        f"{obj}: wrong Mach-O extended-cells input relocation addend")
                reconstructed[pos:pos + 4] = original[pos:pos + 4]
        else:
            require(pool_data(original, origin, isa, lambda address, length: text[address:address + length]) ==
                    tuple(origin + delta for delta in pools), f"{obj}: extended-cells pool addresses differ")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected extended-cells relocation")
    require(reconstructed == original, f"{obj}: extended-cells image differs outside checked relocations")


def linked(executable, os_name, isa, nm, objdump, roots_image, bit_image, fft_receipt, encode_receipt):
    _, size, sites = LAYOUT[isa]
    entry = native.find_local(executable, SYMBOL, nm, size if os_name == "linux" else None)

    def read(address, length):
        return native.code_at(executable, os_name, isa, address, length, SYMBOL)

    code = read(entry, size)
    displacements = []
    for site, callee, operations in zip(sites[::2], CALLEES[::2], (roots_image, bit_image), strict=True):
        expected = b"".join(operations)
        address = native.find_local(executable, callee, nm, len(expected) if os_name == "linux" else None)
        require(native.call_target(code, entry, site, isa) == address,
                f"{executable}: extended-cells call does not reach checked {callee}")
        require(read(address, len(expected)) == expected,
                f"{executable}: extended-cells callee {callee} has different instructions")
        displacements.append(address - entry)
    length = fft.SIZES[isa]
    address = native.find_local(executable, fft.LEAF, nm, length if os_name == "linux" else None)
    require(native.call_target(code, entry, sites[1], isa) == address and
            native.digest(read(address, length)) == fft_receipt["wrapper_sha256"],
            f"{executable}: forward FFT callee differs")
    displacements.append(address - entry)
    length = encode.LAYOUT[isa][2]
    address = native.find_local(executable, encode.WRAPPER, nm, length if os_name == "linux" else None)
    require(native.call_target(code, entry, sites[3], isa) == address and
            native.digest(read(address, length)) == encode_receipt["instruction_sha256"],
            f"{executable}: scalar encoder callee differs")
    displacements.append(address - entry)
    pools = tuple(address - entry for address in pool_data(code, entry, isa, read))
    require(pools[1] == pools[3], "FFT size must use the bit-reversal count buffer")
    suffix = read(entry + size, 2) if isa == "riscv64" else b""
    if isa == "riscv64":
        require(suffix == bytes.fromhex("0000"), f"{executable}: extended-cells return fetch suffix differs")
    return code, (chunks(executable, entry, code, isa, objdump), *displacements, pools, suffix)


def image_source(models):
    output = ["namespace Crypto.Kzg.ExtendedCells"]
    for isa, model in models.items():
        prefix, _, calls = LAYOUT[isa.removesuffix("-sha")]
        if isa.endswith("-sha"):
            prefix += "Sha"
        instructions, roots_delta, reversal_delta, fft_delta, encode_delta, pools, suffix = model
        output += ["", f"def {prefix}RootsDelta : Int := {roots_delta}",
                   f"def {prefix}ReversalDelta : Int := {reversal_delta}",
                   f"def {prefix}FftDelta : Int := {fft_delta}",
                   f"def {prefix}FftCall : Nat := {calls[1]}",
                   f"def {prefix}EncodeDelta : Int := {encode_delta}",
                   f"def {prefix}EncodeCall : Nat := {calls[3]}",
                   f"def {prefix}InverseDelta : Int := {pools[4]}",
                   f"def {prefix}RootsCall : Nat := {calls[0]}",
                   f"def {prefix}ReversalCall : Nat := {calls[2]}",
                   f"def {prefix}RootsOrderDelta : Int := {pools[0]}",
                   f"def {prefix}ReversalOrderDelta : Int := {pools[1]}",
                   f"def {prefix}ReversalStrideDelta : Int := {pools[2]}",
                   *([f"def {prefix}FetchSuffix : Array UInt8 := #[{', '.join(f'0x{byte:02x}' for byte in suffix)}]"] if suffix else []),
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in op) + "]" for op in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.ExtendedCells", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    encode_receipts = encode.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    fft_receipts = fft.check(build, nm, root)
    root_receipts, root_images = roots.verify(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    bit_receipts, bit_images = bit_reversal.verify(build, nm, objdump, lld, lld_link, ld64)
    require((root / roots.IMAGE).read_text() == roots.image_source(root_images), "roots wrapper image differs")
    require((root / bit_reversal.SOURCE).read_text() == bit_reversal.image_source(bit_images), "bit reversal image differs")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-extended-cells-linked-") as directory:
        for target in root_receipts:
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
            code, model = linked(executable, os_name, isa, nm, objdump, root_images[isa][0], bit_images[isa], fft_receipts[target], encode_receipts[target])
            profile = isa + variant if isa == "x86_64" else isa
            require(models.setdefault(profile, model) == model, f"{target}: extended-cells executable differs within profile")
            provenance(obj, os_name, isa, code, model[-2], nm, objdump)
            require(all(item["archive_sha256"] == native.digest(source) and
                        item["object_sha256"] == native.digest(member)
                        for item in (root_receipts[target],bit_receipts[target],fft_receipts[target], encode_receipts[target])),
                    f"{target}: parent and child archive bindings differ")
            evidence = {"archive_member_entry": indexed, "archive_sha256": native.digest(source),
                        "object_sha256": native.digest(member), "instruction_sha256": native.digest(code),
                        "relink_sha256": native.digest(executable.read_bytes()),
                        "callee_encoder": encode_receipts[target],
                        "callee_fft": fft_receipts[target], "inverse": VALUES[4],
                        "order": VALUES[0], "stride": VALUES[2],
                        "callee_roots": root_receipts[target], "callee_bit_reversal": bit_receipts[target]}
            if isa == "riscv64":
                evidence["return_fetch_suffix"] = model[-1].hex()
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(linked(runner, os_name, isa, nm, objdump, root_images[isa][0], bit_images[isa], fft_receipts[target], encode_receipts[target])[1] == model,
                        f"{target}: linked runner extended-cells differs")
                evidence["runner_sha256"] = native.digest(runner.read_bytes())
            results[target] = evidence
    return results, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "extended-cells executable image differs")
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

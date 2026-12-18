#!/usr/bin/env python3
"""Bind each BLS signature aggregation wrapper to all three checked G2 implementations."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import struct

import check_bls_g2_add_linked_images as addition
import check_bls_g2_compress_linked_images as compression
import check_bls_g2_uncompress_linked_images as parsing
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp_mul_linked_images import EXPORTED
from check_bls_fp_pow_linked_images import ONE, ONE_OFFSET, RV_ABSOLUTE_CALL, data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at, signed
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_kzg_fr_inverse_linked_images import call_target, rv_local_target
from check_p256_point_affine_linked_images import literal_address

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsAggregateImage.lean")
ENTRY = "crypto_bls_aggregate"
CHILDREN = (parsing.ENTRY, addition.LEAF, compression.ENTRY)
SIZES = addition.CALLERS[ENTRY][1]
LITERALS = {"arm64": ((0x34, 0x68), 11), "x86_64": ((0x2b, 0x95), bytes.fromhex("488d0d")),
            "riscv64": ((0x4a, 0x7e), 29)}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def entry_region(path, platform, isa, nm):
    size = SIZES[isa]
    if platform == "linux":
        machine = {"arm64": 183, "x86_64": 62, "riscv64": 243}[isa]
        entry, code = read_images(path, nm, machine, 0, 0, {ENTRY: (ENTRY, "T")})[ENTRY]
        require(len(code) == size, f"{path}: wrong aggregation code extent")
        return entry, code
    if platform == "macos":
        return symbol_bytes_macho(path, isa, size, nm, "_" + ENTRY, symbol_kind="T")
    machine = {"arm64": 0xAA64, "x86_64": 0x8664}[isa]
    return symbol_bytes_pe(path, machine, size, nm, ENTRY, symbol_kind="T")


def object_entry(path, nm):
    matches = []
    for row in subprocess.check_output([nm, "-n", path], text=True).splitlines():
        fields = row.split()
        if len(fields) == 3 and fields[2].removeprefix("_") == ENTRY:
            require(fields[1] == "T", f"{path}: aggregation entry is not exported")
            matches.append(int(fields[0], 16))
    require(len(matches) == 1, f"{path}: expected one aggregation entry")
    return matches[0]


def inspect(path, platform, isa, nm, objdump, reports):
    entry, raw = entry_region(path, platform, isa, nm)
    code = chunks(path, entry, raw, isa, objdump)
    suffix = elf_executable_bytes(path, entry + SIZES[isa], 2) if isa == "riscv64" else b""
    require(isa != "riscv64" or suffix == bytes(2), f"{path}: unexpected return fetch suffix")
    children = [region(platform, path, isa, parsing.ENTRY, parsing.SIZES[isa], nm),
                region(platform, path, isa, addition.LEAF, addition.SIZES[isa], nm),
                compression.entry_region(path, platform, isa, nm)]
    for name, (_, body), report in zip(CHILDREN, children, reports, strict=True):
        require(BINDER.sha256(body) == report["code_sha256"], f"{path}: incorrect {name} implementation")
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [addr for addr, _ in children],
            f"{path}: wrong ordered G2 call targets")
    sites, reg = LITERALS[isa]
    literals = []
    for site in sites:
        address = literal_address(isa, raw, entry, site, reg)
        if isa == "arm64":
            require(raw[site+4:site+8] == bytes.fromhex("6be10091"), f"{path}: incorrect ADR offset")
        if isa == "riscv64":
            require(raw[site+8:site+12] == bytes.fromhex("938e8e03"), f"{path}: incorrect AUIPC offset")
        value = address + (0 if isa == "x86_64" else ONE_OFFSET)
        require(data_at(path, platform, isa, value, 48) == ONE, f"{path}: wrong Montgomery one")
        literals.append((site, address - entry))
    require(literals[0][1] == literals[1][1], f"{path}: different infinity constants")
    return code, [site for site, _ in edges], [addr - entry for addr, _ in children], literals, suffix


def branch_target(code, site, kind):
    if kind != "R_RISCV_RVC_BRANCH":
        return rv_local_target(code, site, kind)
    word, = struct.unpack_from("<H", code, site)
    require(word & 0xC003 == 0xC001, "expected RISC-V compressed conditional branch")
    delta = ((word >> 12 & 1) << 8) | ((word >> 10 & 3) << 3) | ((word >> 5 & 3) << 6)
    delta |= ((word >> 3 & 3) << 1) | ((word >> 2 & 1) << 5)
    return site + signed(delta, 9), 2, 0x1C7C


def verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                 *, branches, targets_by_site):
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    expected = list(branches.items())
    patched = bytearray(linked)
    targets = {(offset, kind): name for offset, kind, name in relocs}
    for site, _ in literals:
        source = site + 4 * sum(call < site for call in sites)
        expected.extend(((source, "R_RISCV_PCREL_HI20"), (source, "R_RISCV_RELAX"),
                         (source + 4, "R_RISCV_PCREL_LO12_I"), (source + 4, "R_RISCV_RELAX")))
        address = symbols[targets[(source, "R_RISCV_PCREL_HI20")]] + ONE_OFFSET
        require(symbols[targets[(source + 4, "R_RISCV_PCREL_LO12_I")]] == start + source and
                text[address:address + 48] == ONE, f"{obj}: incorrect constant relocation")
        patched[site:site + 8] = bytes.fromhex("970e0000938e0e00")
    for offset, kind in branches.items():
        site = relaxed(offset)
        target, width, mask = branch_target(linked, site, kind)
        require(target == relaxed(symbols[targets[(offset, kind)]] - start), f"{obj}: incorrect local branch")
        word = int.from_bytes(linked[site:site + width], "little")
        patched[site:site + width] = (word & ~mask).to_bytes(width, "little")
    for source, site, target in reversed(list(zip(source_sites, sites, targets_by_site, strict=True))):
        expected.extend(((source, "R_RISCV_CALL_PLT"), (source, "R_RISCV_RELAX")))
        require(targets[(source, "R_RISCV_CALL_PLT")] == target, f"{obj}: incorrect callable relocation")
        patched[site:site + 4] = RV_ABSOLUTE_CALL
    require(sorted(targets) == sorted(expected) and len(targets) == len(relocs) and
            all(name == "*ABS*" for _, kind, name in relocs if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relocations")
    require(patched == raw, f"{obj}: RISC-V instructions differ outside checked relocations")


def verify_object( obj, platform, isa, model, nm, objdump):
    code, sites, _, literals, _ = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = object_entry(obj, nm)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, literals, relocs, symbols, text,
                     branches={0x44: "R_RISCV_BRANCH", 0xc6: "R_RISCV_RVC_BRANCH",
                               0xe2: "R_RISCV_BRANCH", 0xf4: "R_RISCV_RVC_JUMP", 0xf8: "R_RISCV_RVC_JUMP"},
                     targets_by_site=CHILDREN)
        return
    patched = bytearray(linked)
    expected = []
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, CHILDREN, strict=True):
        if platform == "linux" and target == compression.ENTRY:
            if isa == "arm64":
                expected.append((site, "R_AARCH64_CALL26", target))
                patched[site:site + 4] = bytes.fromhex("00000094")
            else:
                expected.append((site + 1, "R_X86_64_PLT32", target + "-0x4"))
                patched[site:site + 5] = bytes.fromhex("e800000000")
        elif call_kind:
            name = "_" + target if platform == "macos" and target == compression.ENTRY else target
            expected.append((site + (isa == "x86_64"), call_kind, name))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            name = ("_" if platform == "macos" and "_" + target in symbols else "") + target
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call target")
    for site, delta in literals:
        address = start + delta
        literal = address + (ONE_OFFSET if isa == "arm64" else 0)
        require(text[literal:literal + 48] == ONE, f"{obj}: wrong literal bytes")
        if platform == "macos" and isa == "x86_64":
            name = "_" + EXPORTED
            expected.append((site + 3, "X86_64_RELOC_SIGNED", name))
            struct.pack_into("<i", patched, site + 3, address - symbols[name])
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(images):
    namespace = "Crypto.BlsAggregate.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, children, literals, suffix = images[profile]
        deltas = children + [literals[0][1] + (0 if profile.startswith("x86") else ONE_OFFSET)]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Uncompress", "Add", "Compress", "One"), deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    def child(name):
        script = root / "tests" / "runner" / f"check_bls_{name}_linked_images.py"
        return json.loads(subprocess.check_output([sys.executable, "-I", str(script), "--build", str(build)]))

    with ThreadPoolExecutor(max_workers=3) as pool:
        validation, sums, encoded = pool.map(child, ("g2_uncompress", "g2_add", "g2_compress"))
    require(len(validation) == 13 and validation.keys() == sums.keys() == encoded.keys(),
            "the linked callees must cover the same thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-aggregate-linked-") as scratch:
        for profile, parser in validation.items():
            platform, isa = profile.removesuffix("-sha").split("-")
            fast = profile.endswith("-sha")
            folder = build / f"{platform}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member_name = "bls12381x.o" if isa == "x86_64" and fast else "bls12381.o"
            export = ("_" if platform == "macos" else "") + ENTRY
            member = (folder / member_name).read_bytes()
            library = archive.read_bytes()
            require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member,
                    f"{profile}: the archive contains a different object")
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            archive_hash = BINDER.sha256(library)
            member_hash = BINDER.sha256(member)
            reports = (parser, sums[profile], encoded[profile])
            for callee in reports:
                require(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash,
                        f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump", reports)
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: signature aggregation wrapper image differs")
            verify_object(folder / member_name, platform, isa, image, nm, "llvm-objdump")
            code, sites, deltas, literals, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "code_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas, "literal_sites": literals,
                   "callee_code_sha256": {n: a["code_sha256"] for n, a in zip(CHILDREN, reports, strict=True)}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", reports) == image,
                        f"{profile}: runner signature aggregation image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "signature aggregation profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

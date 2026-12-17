#!/usr/bin/env python3
"""Bind the G1 linear combination, both infinity loads and all six calls to the shipped libraries."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes

from check_kzg_fr_inverse_linked_images import code_at, find_local, PUBLIC
from check_kzg_bit_reversal_linked_images import input_address
import check_kzg_fr_canonical_linked_images as canonical
import check_bls_g1_add_standard_images as addition

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/KzgG1LincombImage.lean")
LEAF = "crypto_kzg_g1_lincomb"
ENTRY_EXPORT = PUBLIC
CHILDREN = (canonical.WRAPPER, addition.old.LEAF)
ORDER = (0, 1, 1, 1, 1, 1)
SIZES = {"arm64": 0x234, "x86_64": 0x282, "riscv64": 0x218}
LITERAL = {"arm64": (0x50, 0xC0, 11), "x86_64": (0x43, 0xCE, 11), "riscv64": (0x44, 0xAE, 28)}
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
INFINITY = ((1 << 384) % P).to_bytes(48, "little") * 2 + bytes(48)
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def inspect(path, platform, isa, nm, objdump, receipts):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if platform == "linux" else None)
    raw = code_at(path, platform, isa, entry, size, LEAF)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    def read(address, length):
        return code_at(path, platform, isa, address, length, LEAF)

    def literal(offset, register):
        pc = entry + offset
        if isa != "x86_64":
            return input_address(read, isa, pc, register)
        insn = read(pc, 7)
        require(insn[:3] == bytes((0x4c, 0x8d, 5 | ((register - 8) << 3))),
                f"{path}: expected RIP-relative infinity pointer")
        return pc + 7 + int.from_bytes(insn[3:], "little", signed=True)

    first, second, register = LITERAL[isa]
    infinity = literal(first, register)
    require(infinity == literal(second, register) and infinity % 8 == 0 and read(infinity, 144) == INFINITY,
            f"{path}: wrong Jacobian infinity")
    width = canonical.LAYOUT[isa][2]
    converter = find_local(path, canonical.WRAPPER, nm, width if platform == "linux" else None)
    require(BINDER.sha256(read(converter, width)) == receipts[canonical.WRAPPER]["instruction_sha256"],
            f"{path}: called Fr conversion differs from its verified image")
    add, add_bytes = addition.old.public_wrapper(path, platform, isa, nm)
    require(BINDER.sha256(add_bytes) == receipts[addition.old.LEAF]["wrapper_sha256"],
            f"{path}: called addition differs from its verified image")
    destinations = (converter, add)
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == [destinations[i] for i in ORDER],
            f"{path}: unexpected KZG G1 linear combination call targets")
    return code, [site for site, _ in decoded_calls], [a - entry for a in (*destinations, infinity)], suffix


def image_source(images):
    namespace = "Crypto.Kzg.G1Lincomb.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Canonical", "Add", "Infinity"), deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    validation = canonical.check(build, nm, root)
    children = [validation, addition.check(build, nm, root)]
    require(all(rows.keys() == validation.keys() for rows in children), "different callee profiles")
    require(len(validation) == 13, "canonical conversion must cover all thirteen linked profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="kzg-g1-lincomb-linked-") as scratch:
        for profile in validation:
            receipts = {name: rows[profile] for name, rows in zip(CHILDREN, children, strict=True)}
            platform, isa = profile.removesuffix("-sha").split("-")
            fast = profile.endswith("-sha")
            folder = build / f"{platform}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member_name = "bls12381x.o" if isa == "x86_64" and fast else "bls12381.o"
            export = ("_" if platform == "macos" else "") + ENTRY_EXPORT
            member = (folder / member_name).read_bytes()
            library = archive.read_bytes()
            require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member,
                    f"{profile}: the archive contains a different object")
            index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
            archive_hash = BINDER.sha256(library)
            member_hash = BINDER.sha256(member)
            require(all(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash
                        for callee in receipts.values()),
                    f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump", receipts)
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: G1 linear combination wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas[:-1],
                   "infinity_delta": deltas[-1], "infinity_sha256": BINDER.sha256(INFINITY),
                   "children": receipts}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", receipts) == image,
                        f"{profile}: runner G1 linear combination image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "G1 linear combination profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Bind the KZG G1 validator and its infinity literals to the linked point validator."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes
from check_kzg_fr_inverse_linked_images import code_at

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/KzgValidateG1Image.lean")
LEAF = "crypto_kzg_validate_g1"
ENTRY_EXPORT = "crypto_bls_key_validate"
CHILDREN = ("crypto_bls_key_validate_point",)
SIZES = {"arm64": 0x114, "riscv64": 0x10a, "x86_64": 0x11b}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


# Offsets of the two loads of the pinned native Montgomery representation of one.
LITERALS = {"arm64": (0x74, 0x98), "riscv64": (0x6c, 0x8e), "x86_64": (0x4b, 0x84)}
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f624"
        "1eabfffeb153ffffb9feffffffffaaab", 16)
ONE = (2**384 % P).to_bytes(48, "little")


def signed(value, size):
    return (value ^ (1 << (size - 1))) - (1 << (size - 1))


def literal_address(raw, entry, offset, isa):
    pc = entry + offset
    if isa == "x86_64":
        require(raw[offset:offset + 3] == b"\x48\x8d\x0d", "expected RIP-relative LEA into rcx")
        return pc + 7 + struct.unpack_from("<i", raw, offset + 3)[0]
    word, = struct.unpack_from("<I", raw, offset)
    if isa == "arm64":
        require(word & 0x9f00001f == 0x1000000b, "expected ADR into x11")
        require(struct.unpack_from("<I", raw, offset + 4)[0] == 0x9100e16b,
                "expected ADD x11, x11, #56")
        return pc + signed(((word >> 5 & 0x7ffff) << 2) | (word >> 29 & 3), 21) + 56
    _, lo, extra = struct.unpack_from("<III", raw, offset)
    require(word & 0xfff == 0xe97 and lo & 0xfffff == 0xe8e93 and extra == 0x038e8e93,
            "expected AUIPC and ADDI into t4 followed by the field-record offset")
    return pc + (signed(word >> 12, 20) << 12) + signed(lo >> 20, 12) + 56


def inspect(path, platform, isa, nm, objdump):
    size = SIZES[isa]
    entry, raw = region(platform, path, isa, LEAF, size, nm)
    constants = [literal_address(raw, entry, offset, isa) for offset in LITERALS[isa]]
    require(constants[0] == constants[1], "infinity coordinates must load the same constant")
    require(code_at(path, platform, isa, constants[0], len(ONE), LEAF) == ONE,
            f"{path}: incorrect Montgomery one literal")
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = [BINDER.symbol(path, nm, leaf=name, elf=platform == "linux")[0]
                     for name in CHILDREN]
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected KZG G1 validation call targets")
    return code, [site for site, _ in decoded_calls], [target - entry for target in child_entries], suffix, constants[0] - entry


def image_source(images):
    namespace = "Crypto.KzgValidateG1.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix, literal_delta = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Point",), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}OneDelta : Int := {literal_delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    script = root / "tests" / "runner" / "check_bls_key_validate_point_linked_images.py"
    point = json.loads(subprocess.check_output([sys.executable, "-I", str(script), "--build", str(build)]))
    require(len(point) == 13, "the linked callee must cover all thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="kzg-validate-g1-linked-") as scratch:
        for profile, callee in point.items():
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
            require(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash,
                    f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump")
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: KZG G1 validation wrapper image differs")
            code, sites, deltas, suffix, literal_delta = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "one_delta": literal_delta,
                   "one_sha256": BINDER.sha256(ONE), "call_sites": sites, "callee_deltas": deltas,
                   "children": {"key_validate_point": callee}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump") == image,
                        f"{profile}: runner key validation image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "KZG G1 validation profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

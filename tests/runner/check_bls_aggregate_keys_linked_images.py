#!/usr/bin/env python3
"""Bind each BLS public key aggregation wrapper to the two already checked linked callees."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
from check_bls_fp_add_standard_linked_images import chunks, elf_executable_bytes

from check_kzg_fr_inverse_linked_images import code_at
from check_kzg_fr_mul_linked_images import signed
import check_bls_g1_add_affine_linked_images as mixed
import check_bls_key_validate_point_linked_images as validate

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsAggregateKeysImage.lean")
LEAF = "crypto_bls_aggregate_keys"
ENTRY_EXPORT = "crypto_bls_eth_aggregate_pubkeys"
CHILDREN = (validate.LEAF, mixed.LEAF)
SIZES = mixed.CALLERS[LEAF]
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def constants(raw, isa):
    def word(i):
        return int.from_bytes(raw[i:i + 4], "little")

    def adr(i, reg):
        op = word(i)
        require(op & 0x9f00001f == 0x10000000 + reg, "expected ARM64 ADR")
        return i + signed(((op >> 5) & 0x7ffff) << 2 | ((op >> 29) & 3), 21)

    def rip(i, opcode):
        require(raw[i:i+3] == bytes.fromhex(opcode), "expected RIP-relative LEA")
        return i + 7 + signed(word(i + 3), 32)

    def auipc(i, reg):
        hi, lo = word(i), word(i + 4)
        require(hi & 0xfff == reg << 7 | 0x17 and lo & 0xfffff == reg << 15 | reg << 7 | 0x13,
                "expected AUIPC and ADDI into the same register")
        return i + signed(hi & 0xfffff000, 32) + signed(lo >> 20, 12)

    if isa == "arm64":
        require(all(word(i + 4) == 0x9100e16b for i in (0x34, 0x58)), "expected field one adjustment")
        return [adr(i, 11) + 56 for i in (0x34, 0x58)]
    if isa == "x86_64":
        return [rip(i, "488d0d") for i in (0x2b, 0x64)]
    require(all(word(i + 8) == 0x038e8e93 for i in (0x2e, 0x50)), "expected field one adjustment")
    return [auipc(i, 29) + 56 for i in (0x2e, 0x50)]


def inspect(path, platform, isa, nm, objdump):
    size = SIZES[isa]
    entry, raw = region(platform, path, isa, LEAF, size, nm)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = [region(platform, path, isa, child.LEAF, child.SIZES[isa], nm)[0]
                     for child in (validate, mixed)]
    first, second = constants(raw, isa)
    require(first == second and code_at(path, platform, isa, entry + first, 48, LEAF) == mixed.MONTGOMERY_ONE,
            f"{path}: field one differs")
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected BLS public key aggregation call targets")
    return code, [site for site, _ in decoded_calls], [target - entry for target in child_entries] + [first], suffix


def image_source(images):
    namespace = "Crypto.BlsAggregateKeys.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Validate", "Add", "One"), deltas, strict=True):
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

    with ThreadPoolExecutor(max_workers=2) as pool:
        validation, addition = pool.map(child, ("key_validate_point", "g1_add_affine"))
    require(len(validation) == 13 and validation.keys() == addition.keys(),
            "the linked callees must cover the same thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-aggregate-keys-linked-") as scratch:
        for profile, parser in validation.items():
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
            predicate = addition[profile]
            for callee in (parser, predicate):
                require(callee["archive_sha256"] == archive_hash and callee["object_sha256"] == member_hash,
                        f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump")
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: public key aggregation wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas[:2], "one_delta": deltas[2],
                   "children": {"key_validate_point": parser, "g1_add_affine": predicate}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump") == image,
                        f"{profile}: runner public key aggregation image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "public key aggregation profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

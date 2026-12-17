#!/usr/bin/env python3
"""Bind the G1 FFT, the stride literal and all six calls to the shipped libraries."""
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
import check_kzg_bit_reversal_linked_images as reversal
import check_kzg_fr_canonical_linked_images as canonical
import check_bls_g1_mul_standard_profiles as mul
import check_bls_g1_neg_linked_images as neg

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/KzgG1FftImage.lean")
LEAF = "crypto_kzg_g1_fft"
ENTRY_EXPORT = PUBLIC
CHILDREN = (reversal.LEAF, canonical.WRAPPER, "crypto_bls_g1_mul", neg.G1, mul.addition.old.LEAF)
ORDER = (0, 1, 2, 3, 4, 4)
SIZES = {"arm64": 0x10C, "x86_64": 0x128, "riscv64": 0xE0}
LITERAL = {"arm64": (0x30, 2), "x86_64": (0x1A, 2), "riscv64": (0x24, 12)}
STRIDE = (144).to_bytes(8, "little")
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


def inspect(path, platform, isa, nm, objdump, receipts):
    size = SIZES[isa]
    entry = find_local(path, LEAF, nm, size if platform == "linux" else None)
    raw = code_at(path, platform, isa, entry, size, LEAF)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    def read(address, length):
        return code_at(path, platform, isa, address, length, LEAF)

    offset, register = LITERAL[isa]
    stride = input_address(read, isa, entry + offset, register)
    require(stride % 8 == 0 and read(stride, 8) == STRIDE, f"{path}: wrong entry stride")
    sizes = (reversal.LAYOUT[isa][2], canonical.LAYOUT[isa][2], mul.SIZES[isa],
             neg.LAYOUT[isa][2], mul.addition.old.WRAPPER[isa])
    keys = ("instruction_sha256", "instruction_sha256", "scalar_sha256",
            "instruction_sha256", "wrapper_sha256")
    destinations = []
    for name, length, key in zip(CHILDREN, sizes, keys, strict=True):
        if name == neg.G1:
            address, raw_child, _ = neg.check_linked(path, platform, isa, nm)
        elif name == mul.addition.old.LEAF:
            address, raw_child = mul.addition.old.public_wrapper(path, platform, isa, nm)
        else:
            address = find_local(path, name, nm, length if platform == "linux" else None)
            raw_child = read(address, length)
        require(len(raw_child) == length and BINDER.sha256(raw_child) == receipts[name][key],
                f"{path}: called {name} differs from its verified image")
        destinations.append(address)
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == [destinations[i] for i in ORDER],
            f"{path}: unexpected KZG G1 FFT call targets")
    return code, [site for site, _ in decoded_calls], [a - entry for a in (*destinations, stride)], suffix


def image_source(images):
    namespace = "Crypto.Kzg.G1Fft.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Reversal", "Canonical", "Mul", "Neg", "Add", "Stride"), deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    validation = reversal.check(build, nm, root)
    scalar = mul.check(build, nm, root)
    # The scalar checker records its archive binding in the same-profile addition receipt.
    addition = {profile: receipt["children"] for profile, receipt in scalar.items()}
    children = [validation, canonical.check(build, nm, root), scalar, neg.check(build, nm, root), addition]
    require(all(rows.keys() == validation.keys() for rows in children), "different callee profiles")
    require(len(validation) == 13, "bit reversal must cover all thirteen linked profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="kzg-g1-fft-linked-") as scratch:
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
                        for callee in (receipts[name] for name in CHILDREN if name != "crypto_bls_g1_mul")),
                    f"{profile}: linked caller and callee select different objects")
            probe = Path(scratch) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump", receipts)
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: G1 FFT wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas[:-1],
                   "stride_delta": deltas[-1], "stride_sha256": BINDER.sha256(STRIDE),
                   "children": receipts}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", receipts) == image,
                        f"{profile}: runner G1 FFT image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "G1 FFT profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

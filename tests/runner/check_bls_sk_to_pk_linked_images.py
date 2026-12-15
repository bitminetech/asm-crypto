#!/usr/bin/env python3
"""Bind each BLS public key derivation to its generator, field constants and all three callees."""
import argparse
from concurrent.futures import ProcessPoolExecutor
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
from check_kzg_fr_inverse_linked_images import code_at

import check_bls_secret_key_linked_images as secret
import check_bls_g1_mul_standard_profiles as mul
import check_bls_g1_compress_linked_images as compress
from check_kzg_fr_mul_linked_images import signed

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsSkToPkImage.lean")
LEAF = "crypto_bls_sk_to_pk"
ENTRY_EXPORT = LEAF
CHILDREN = ("crypto_bls_secret_key", "crypto_bls_g1_mul", "crypto_bls_g1_compress")
SIZES = {"arm64": 0xd8, "riscv64": 0xa2, "x86_64": 0x15f}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}


# EthLib.Cryptography.Bls.G1.generator in the native Montgomery domain.
P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
GX = 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
GY = 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1


def montgomery(value):
    return ((value << 384) % P).to_bytes(48, "little")


GENERATOR = montgomery(GX) + montgomery(GY)
ONE = montgomery(1)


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
        require(word(0x78) == 0x9100e16b, "expected field one adjustment")
        return adr(0x38, 9), adr(0x74, 11) + 56
    if isa == "x86_64":
        return rip(0x2c, "4c8d25"), rip(0xe4, "488d0d")
    require(word(0x54) == 0x038e8e93, "expected field one adjustment")
    return auipc(0x2a, 5), auipc(0x4c, 29) + 56


def public_entry(path, platform, nm, size, name=LEAF):
    symbols = subprocess.check_output([nm, *(["-S"] if platform == "linux" else []), "-n", str(path)], text=True).splitlines()
    export = ("_" if platform == "macos" else "") + name
    matches = [row.split() for row in symbols if row.split()[-1:] == [export]]
    require(len(matches) == 1 and matches[0][-2] == "T", f"{path}: missing public entry")
    entry = int(matches[0][0], 16)
    if platform == "linux":
        require(int(matches[0][1], 16) == size, f"{path}: public entry size differs")
    return entry


def inspect(path, platform, isa, nm, objdump, parser):
    size = SIZES[isa]
    entry = public_entry(path, platform, nm, size)
    raw = code_at(path, platform, isa, entry, size, LEAF)
    suffix = elf_executable_bytes(path, entry + size, 2) if isa == "riscv64" else b""
    code = chunks(path, entry, raw, isa, objdump)
    child_entries = [public_entry(path, platform, nm, compress.SIZES[isa], name) if name == compress.ENTRY
                     else BINDER.symbol(path, nm, leaf=name, elf=platform == "linux")[0]
                     for name in CHILDREN]
    decoded_calls = calls(code, entry, isa)
    require([target for _, target in decoded_calls] == child_entries,
            f"{path}: unexpected BLS public key derivation call targets")
    generator, one = constants(raw, isa)
    require(code_at(path, platform, isa, entry + generator, 96, LEAF) == GENERATOR,
            f"{path}: generator coordinates differ")
    require(code_at(path, platform, isa, entry + one, 48, LEAF) == ONE,
            f"{path}: field one differs")
    require(secret.inspect(path, platform, isa, nm, objdump) == parser, f"{path}: scalar parser differs")
    deltas = [target - entry for target in child_entries] + [generator, one]
    return code, [site for site, _ in decoded_calls], deltas, suffix


def image_source(images):
    namespace = "Crypto.BlsSkToPk.Image"
    lines = [f"namespace {namespace}", ""]
    for name, data in (("generatorX", GENERATOR[:48]), ("generatorY", GENERATOR[48:]), ("fieldOne", ONE)):
        lines.append(f"def {name} : Nat := 0x{int.from_bytes(data, 'little'):096x}")
    for profile, tag in TAGS.items():
        code, sites, deltas, suffix = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for name, delta in zip(("Secret", "Multiply", "Compress", "Generator", "One"), deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines.append("]")
        if suffix:
            lines.append(f"def {tag}FetchSuffix : Array UInt8 := #[" +
                         ", ".join(f"0x{byte:02x}" for byte in suffix) + "]")
    return "\n".join([*lines, "", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    parsers = secret.linux_images(build, nm, "llvm-objdump")
    require((root / secret.IMAGE).read_text() == secret.render(parsers), "secret key image differs")
    with ProcessPoolExecutor(max_workers=2) as pool:
        task = pool.submit(mul.check, build, nm, root)
        compression = compress.check(build, nm, root)
        multiplication = task.result()
    require(len(compression) == 13 and compression.keys() == multiplication.keys(),
            "both callees must cover all thirteen profiles")
    images, report = {}, {}
    with TemporaryDirectory(prefix="bls-sk-to-pk-linked-") as scratch:
        for profile, callee in compression.items():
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
            image = inspect(probe, platform, isa, nm, "llvm-objdump", parsers[isa])
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: public key derivation wrapper image differs")
            code, sites, deltas, suffix = image
            row = {"archive_sha256": archive_hash, "object_sha256": member_hash,
                   "archive_member_offset": index, "relink_sha256": BINDER.sha256(probe.read_bytes()),
                   "wrapper_sha256": BINDER.sha256(b"".join(code)),
                   "fetch_suffix_hex": suffix.hex(), "call_sites": sites, "callee_deltas": deltas[:3],
                   "generator_offset": deltas[3], "one_offset": deltas[4],
                   "children": {"secret_key": {"modulus_offset": parsers[isa][0],
                                                "instructions_sha256": BINDER.sha256(b"".join(parsers[isa][1]))},
                                "g1_mul": multiplication[profile], "g1_compress": callee}}
            if platform != "macos":
                runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                require(inspect(runner, platform, isa, nm, "llvm-objdump", parsers[isa]) == image,
                        f"{profile}: runner public key derivation image differs")
                row["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            report[profile] = row
    source = image_source(images)
    if generate:
        (root / MODEL).write_text(source)
    else:
        require((root / MODEL).read_text() == source, "public key derivation profile differs from the Lean image")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

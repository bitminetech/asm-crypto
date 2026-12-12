"""Bind the Ed25519 scalar reduction, Montgomery children, and constants."""

import argparse
import json
from pathlib import Path
import re
import struct
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_bls_fp6_neg_linked_images import region, relink
from check_modular_add_linked_images import TARGETS, elf_code, source_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_x25519_invert_linked_images import decode_call, instruction_word, signed
from check_x86_sha256_artifacts import archive_binding
from check_kzg_fr_mul_linked_images import elf_executable_bytes

ROUTINES = {
    "reduce": "crypto_ed25519_scalar_reduce",
    "multiply": "crypto_ed25519_scalar_mul",
    "add": "crypto_ed25519_scalar_add",
}
IMAGES = {
    "reduce": "lean/Models/Ed25519ScalarReduceImage.lean",
    "multiply": "lean/Models/Ed25519ScalarMulImage.lean",
    "add": "lean/Models/Ed25519ScalarAddImage.lean",
}
CALL_SITES = {
    "arm64": (108, 128, 148, 188),
    "x86_64": (112, 134, 155, 210),
    "riscv64": (96, 110, 122, 144),
}
ENTRY = "crypto_ed25519_public_key"
LEAF = ROUTINES["reduce"]


def modulus_record(root):
    text = (root / "lean/Proofs/Ed25519ScalarReduce/Modulus.lean").read_text()
    inverse = re.search(r"^def negativeInverse : Nat := (0x[0-9A-F]+)$", text, re.M)
    raw = re.search(r"^def modulusWords : List Nat := \[(.*?)^\]", text, re.M | re.S)
    require(inverse is not None and raw is not None, "missing scalar modulus record")
    words = raw[1].replace("negativeInverse", inverse[1]).split(",")
    require(len(words) == 17, "unexpected scalar modulus size")
    return struct.pack("<17Q", *(int(word.strip(), 0) for word in words))


def modulus_delta(isa, code):
    if isa == "x86_64":
        require(code[20:23] == bytes.fromhex("48 8d 2d"), "expected RIP-relative LEA into rbp")
        return 27 + int.from_bytes(code[23:27], "little", signed=True)
    if isa == "arm64":
        word = instruction_word(code, 36)
        require(word & 0x9f00001f == 0x10000014, "expected ADR to x20")
        return 36 + signed(((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3), 21)
    upper, lower = (instruction_word(code, offset) for offset in (30, 34))
    require(upper & 0xfff == 0x497 and lower & 0xfffff == 0x48493, "expected AUIPC/ADDI to s1")
    return 30 + (signed(upper >> 12, 20) << 12) + signed(lower >> 20, 12)


def inspect(path, os_name, isa, nm, expected, pool):
    images = {}
    for key, symbol in ROUTINES.items():
        images[key] = region(os_name, path, isa, symbol, len(expected[key]), nm)
        require(images[key][1] == expected[key], f"{path}: {symbol} differs from the Lean image")
    entry, code = images["reduce"]
    calls = ("multiply", "multiply", "add", "multiply")
    observed = [decode_call(isa, code, off) for off in CALL_SITES[isa]]
    require(observed == [images[key][0] - entry for key in calls], f"{path}: scalar call targets differ")
    delta = modulus_delta(isa, code)
    literal = entry + delta
    if os_name == "linux":
        actual = elf_executable_bytes(path, literal, len(pool))
    elif os_name == "macos":
        actual = macho_code_at(path, isa, literal, len(pool), leaf=LEAF)
    else:
        actual = pe_code_at(path, isa, literal, len(pool), leaf=LEAF)
    require(actual == pool, f"{path}: scalar modulus bytes differ")
    result = {"executable_sha256": sha256(path.read_bytes()), "entry": entry,
              "calls": observed, "modulus_delta": delta, "modulus_sha256": sha256(actual)}
    if isa == "riscv64":
        suffixes = {}
        for kind, symbol in ROUTINES.items():
            _, _, tail = elf_code(path, TARGETS[isa][1], len(expected[kind]), nm, symbol, 2)
            require(tail == bytes.fromhex("1300"), f"{path}: {symbol} return-fetch parcel differs")
            suffixes[kind] = tail.hex()
        result["return_fetch_suffixes"] = suffixes
    return result


def check(build, nm, root):
    pool = modulus_record(root)
    evidence = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, _) in TARGETS.items():
            expected = {key: source_bytes((root / model).read_text(), namespace)
                        for key, model in IMAGES.items()}
            platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for platform in platforms:
                target = f"{platform}-{isa}"
                folder = build / target
                for fast in ((False,) if isa == "riscv64" else (False, True)):
                    name = target + ("-sha" if fast else "")
                    library = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    obj = (folder / "ed25519.o").read_bytes()
                    archive = library.read_bytes()
                    export = f"_{ENTRY}" if platform == "macos" else ENTRY
                    if not fast: require(archive_object(archive, "ed25519.o") == obj, f"{name}: object differs from archive")
                    member = archive_binding(platform, archive, obj, export.encode(), "ed25519.o")
                    probe = Path(temporary) / name
                    relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    receipt = {"archive_sha256": sha256(archive), "object_sha256": sha256(obj),
                               "archive_entry": member, "relink": inspect(probe, platform, isa, nm, expected, pool)}
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                        receipt["runner"] = inspect(runner, platform, isa, nm, expected, pool)
                    evidence[name] = receipt
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--objects-and-models", type=Path, default=ROOT)
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", options.objects_and_models), indent=2, sort_keys=True))

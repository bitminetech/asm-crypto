"""Check P-256 point doubling instructions, field calls and literals in linked artifacts."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from p256_profile_images import packages
from check_bls_fp6_neg_linked_images import region, relink
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_modular_add_linked_images import TARGETS, source_bytes
from check_p256_point_load_linked_images import constants
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_x25519_invert_linked_images import decode_call, instruction_word, signed
from check_x86_sha256_artifacts import archive_binding

ENTRY = "crypto_p256_point_double"
EXPORT = "crypto_p256_ecdh"
MODELS = {
    ENTRY: "P256PointDoubleImage",
    "crypto_p256_mod_mul": "Ed25519ScalarMulImage",
    "crypto_p256_mod_add": "Ed25519ScalarAddImage",
    "crypto_p256_mod_sub": "Secp256k1ModSubImage",
}


FETCH_SUFFIX = dict(zip(MODELS, ("1300", "1300", "1300", "0100")))
CALLER = {
    "arm64": (168, "e0030091e1830191"),
    "x86_64": (295, "488d3c24488d742460"),
    "riscv64": (160, "0a858c10"),
}


def verify_call(isa, caller, body, base):
    offset, pattern = CALLER[isa]
    setup = bytes.fromhex(pattern)
    require(body[offset - len(setup):offset] == setup, "point_mul double arguments differ")
    require(caller + decode_call(isa, body, offset) == base, "point_mul double target differs")


def definition_list(source, key):
    pattern = rf"^def {key} : List Nat := \[([0-9, ]+)\]$"
    match = re.search(pattern, source, re.MULTILINE)
    require(match is not None, f"Missing point-double {key}")
    return [int(item) for item in match[1].split(",")]


def literal_address(isa, code, base, offset, register):
    if isa == "x86_64":
        require(code[offset : offset + 3] == bytes((0x4c, 0x8d, register)),
                "P-256 point double literal LEA differs")
        return base + offset + 7 + signed(instruction_word(code, offset + 3), 32)
    word = instruction_word(code, offset)
    if isa == "arm64":
        require(word & 0x9F00001F == (0x10000000 | register),
                "P-256 point double literal ADR differs")
        displacement = signed(((word >> 5) & 0x7FFFF) * 4 + ((word >> 29) & 3), 21)
        return base + offset + displacement
    lo = instruction_word(code, offset + 4)
    require(word & 0xFFF == ((register << 7) | 0x17), "P-256 literal AUIPC differs")
    require(lo & 0xFFFFF == ((register << 15) | (register << 7) | 0x13),
            "P-256 point double literal ADDI differs")
    return base + offset + (signed(word >> 12, 20) << 12) + signed(lo >> 20, 12)


def inspect(path, platform, isa, nm, expected, layout, table_bytes):
    entries = {}
    for symbol, image in expected.items():
        entries[symbol], code = region(platform, path, isa, symbol, len(image), nm)
        require(code == image, f"{path}: {symbol} differs from the Lean image")
        if isa == "riscv64":
            suffix = elf_executable_bytes(path, entries[symbol] + len(image), 2)
            require(suffix.hex() == FETCH_SUFFIX[symbol], f"{path}: {symbol} fetch suffix differs")
    base = entries[ENTRY]
    offset, _ = CALLER[isa]
    caller, body = region(platform, path, isa, "crypto_p256_point_mul", {"arm64": 364, "x86_64": 504, "riscv64": 344}[isa], nm)
    verify_call(isa, caller, body, base)
    call_sites, call_kinds, literal_sites = layout
    calls = [decode_call(isa, expected[ENTRY], offset) for offset in call_sites]
    require(calls == [entries[f"crypto_p256_mod_{kind}"] - base for kind in call_kinds],
            f"{path}: P-256 point double call targets differ")
    registers = {"x86_64": (0x3d, 0x35), "arm64": (28, 27), "riscv64": (27, 26)}[isa]
    addresses = []
    for offset, register, table in zip(literal_sites, registers, table_bytes):
        address = literal_address(isa, expected[ENTRY], base, offset, register)
        addresses.append(address)
        if platform == "linux":
            data = elf_executable_bytes(path, address, len(table))
        elif platform == "macos":
            data = macho_code_at(path, isa, address, len(table), leaf=ENTRY)
        else:
            data = pe_code_at(path, isa, address, len(table), leaf=ENTRY)
        require(data == table, f"{path}: P-256 point double literals differ")
    return {
        "entry": base,
        "point_mul_call": caller + offset,
        **({"fetch_suffix": FETCH_SUFFIX} if isa == "riscv64" else {}),
        "code_sha256": {symbol: sha256(image) for symbol, image in expected.items()},
        "calls": calls,
        "constants": [address - base for address in addresses],
        "constant_sha256": [sha256(table) for table in table_bytes],
    }


def check(build, nm, root, *, all_profiles=False):
    results = {}
    modulus, coefficient = constants(root)
    schedule = (root / "lean/Proofs/P256PointDouble/ScheduleLayout.lean").read_text()
    kinds = re.findall(r"⟨\.(mul|add|sub),", schedule)
    require(len(kinds) == 34, "P-256 point double schedule must have 34 calls")
    image_source = (root / "lean/Models/P256PointDoubleImage.lean").read_text()
    with TemporaryDirectory() as directory:
        for isa, (namespace, _) in TARGETS.items():
            expected = {
                symbol: source_bytes((root / f"lean/Models/{model}.lean").read_text(), namespace)
                for symbol, model in MODELS.items()
            }
            image = image_source.split(f"namespace Crypto.P256.PointDoubleImage.{namespace}\n", 1)[1]
            image = image.split(f"end Crypto.P256.PointDoubleImage.{namespace}", 1)[0]
            sites = definition_list(image, "callSites")
            literals = definition_list(image, "literalSites")
            require(len(sites) == len(kinds) and len(literals) == 2,
                    f"{isa}: P-256 point double instruction counts differ")
            layout = sites, kinds, literals
            for platform, target, library, archive, store, runner in packages(build, isa, all_profiles):
                export = "_" + EXPORT if platform == "macos" else EXPORT
                probe = Path(directory) / target
                relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                tables = modulus, coefficient
                evidence = {
                    "archive_sha256": sha256(archive),
                    "object_sha256": sha256(store),
                    "archive_entry": archive_binding(platform, archive, store, export.encode(), "p256.o"),
                    "relink": inspect(probe, platform, isa, nm, expected, layout, tables),
                }
                if platform != "macos":
                    evidence["runner"] = {
                        **inspect(runner, platform, isa, nm, expected, layout, tables),
                        "executable_sha256": sha256(runner.read_bytes()),
                    }
                results[target] = evidence
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--all-profiles", action="store_true", help="include accelerated archives and runners")
    options = parser.parse_args()
    print(json.dumps(check(options.build, options.nm, ROOT, all_profiles=options.all_profiles), indent=2, sort_keys=True))

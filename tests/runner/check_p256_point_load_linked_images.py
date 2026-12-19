"""Check linked P-256 loader instructions, arithmetic edges, and constants."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_bls_fp_mul_linked_images import accelerated_object
from check_arm64_artifacts import archive_object, require
from check_bls_fp6_neg_linked_images import region, relink
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_modular_add_linked_images import TARGETS, source_bytes
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_x25519_invert_linked_images import decode_call, instruction_word, signed
from check_x86_sha256_artifacts import archive_binding

ENTRY = "crypto_p256_point_load"
ARCHIVE_ENTRY = "crypto_p256_ecdh"
MODELS = {
    ENTRY: "P256PointLoadImage",
    "crypto_p256_mod_mul": "Ed25519ScalarMulImage",
    "crypto_p256_mod_add": "Ed25519ScalarAddImage",
    "crypto_p256_mod_sub": "Secp256k1ModSubImage",
}
CALLS = ("mul", "mul", "mul", "mul", "add", "add", "sub", "add", "mul")
SITES = {
    "arm64": (216, 236, 280, 300, 320, 340, 360, 380, 400),
    "x86_64": (230, 251, 302, 322, 341, 362, 384, 408, 429),
    "riscv64": (818, 834, 878, 890, 902, 914, 926, 944, 960),
}
LITERALS = {"arm64": (40, 368), "x86_64": (23, 394), "riscv64": (32, 932)}


def literal_addresses(isa, code, base):
    pool, coefficient = LITERALS[isa]
    if isa == "arm64":
        offsets = []
        for off, register in ((pool, 28), (coefficient, 1)):
            word = instruction_word(code, off)
            require(word & 0x9F00001F == (0x10000000 | register), "P-256 literal ADR differs")
            displacement = signed(((word >> 5) & 0x7FFFF) * 4 + ((word >> 29) & 3), 21)
            offsets.append(base + off + displacement)
        return tuple(offsets)
    if isa == "x86_64":
        offsets = []
        for off, opcode in ((pool, "4c 8d 3d"), (coefficient, "48 8d 35")):
            require(code[off : off + 3] == bytes.fromhex(opcode), "P-256 literal LEA differs")
            displacement = int.from_bytes(code[off + 3 : off + 7], "little", signed=True)
            offsets.append(base + off + 7 + displacement)
        return tuple(offsets)
    offsets = []
    for off, register in ((pool, 27), (coefficient, 11)):
        hi, lo = (instruction_word(code, i) for i in (off, off + 4))
        require(hi & 0xFFF == ((register << 7) | 0x17), "P-256 literal AUIPC differs")
        expected = (register << 15) | (register << 7) | 0x13
        require(lo & 0xFFFFF == expected, "P-256 literal ADDI differs")
        offsets.append(base + off + (signed(hi >> 12, 20) << 12) + signed(lo >> 20, 12))
    return tuple(offsets)


def constants(root):
    text = (root / "lean/Reference/P256PointLoad.lean").read_text()
    definitions = {line.split()[1]: int(line.split()[-1], 16) for line in text.splitlines()
                   if line.startswith(("def prime : Nat := 0x", "def coefficient : Nat := 0x"))}
    prime, coefficient = definitions["prime"], definitions["coefficient"]
    word_radix = 2**64
    radix = 2**256
    modulus = (
        prime.to_bytes(32, "little")
        + ((-pow(prime, -1, word_radix)) % word_radix).to_bytes(8, "little")
        + (radix % prime).to_bytes(32, "little")
        + ((radix * radix) % prime).to_bytes(32, "little")
    )
    return modulus, ((coefficient * radix) % prime).to_bytes(32, "little")


# Offsets of each call and the two argument-setting instructions before it.
CALLERS = {
    "arm64": ((52, "e00315aae1830091"), (60, "e00313aae1030091")),
    "x86_64": ((34, "4c89e7488d742420"), (43, "4c89e7488d3424")),
    "riscv64": ((38, "4e850c10"), (76, "26858a85")),
}
FETCH_SUFFIX = dict(zip(MODELS, ("0100", "1300", "1300", "0100")))


def inspect(path, os_name, isa, nm, expected, tables):
    targets = {}
    for symbol, image in expected.items():
        addr, code = region(os_name, path, isa, symbol, len(image), nm)
        require(code == image, f"{path}: {symbol} differs from the Lean image")
        if isa == "riscv64":
            tail = elf_executable_bytes(path, addr + len(image), 2)
            require(tail.hex() == FETCH_SUFFIX[symbol], f"{path}: {symbol} fetch suffix differs")
        targets[symbol] = addr
    base = targets[ENTRY]
    symbols = subprocess.check_output([nm, "-n", path], text=True).splitlines()
    edges = {}
    for name, (site, setup) in zip(("crypto_p256_ecdh", "crypto_p256_verify"), CALLERS[isa]):
        label = "_" + name if os_name == "macos" else name
        addresses = [int(row[0], 16) for line in symbols if len(row := line.split()) == 3
                     and row[1:] == ["T", label]]
        require(len(addresses) == 1, f"{path}: expected one exported {label}")
        start = addresses[0]
        width = site + (5 if isa == "x86_64" else 4)
        if os_name == "linux":
            caller = elf_executable_bytes(path, start, width)
        elif os_name == "macos":
            caller = macho_code_at(path, isa, start, width, leaf=name)
        else:
            caller = pe_code_at(path, isa, start, width, leaf=name)
        require(caller[site - len(setup)//2:site].hex() == setup, f"{path}: {name} argument setup differs")
        require(start + decode_call(isa, caller, site) == base, f"{path}: {name} call target differs")
        edges[name] = {"call": site, "argument_bytes": setup}
    calls = [decode_call(isa, expected[ENTRY], offset) for offset in SITES[isa]]
    require(calls == [targets[f"crypto_p256_mod_{kind}"] - base for kind in CALLS],
            f"{path}: P-256 loader call targets differ")
    offsets = literal_addresses(isa, expected[ENTRY], base)
    require(len(offsets) == len(tables), f"{path}: P-256 literal instructions differ")
    for address, table in zip(offsets, tables):
        if os_name == "linux":
            data = elf_executable_bytes(path, address, len(table))
        elif os_name == "macos":
            data = macho_code_at(path, isa, address, len(table), leaf=ENTRY)
        else:
            data = pe_code_at(path, isa, address, len(table), leaf=ENTRY)
        require(data == table, f"{path}: P-256 constants differ")
    return {
        "entry": base,
        "code_sha256": {symbol: sha256(image) for symbol, image in expected.items()},
        "calls": calls,
        "callers": edges,
        **({"fetch_suffix": FETCH_SUFFIX} if isa == "riscv64" else {}),
        "constants": [address - base for address in offsets],
        "constant_sha256": [sha256(table) for table in tables],
    }


def check(build, nm, root):
    tables = constants(root)

    def check_isa(isa):
        namespace, _ = TARGETS[isa]
        expected = {symbol: source_bytes((root / f"lean/Models/{model}.lean").read_text(), namespace)
                    for symbol, model in MODELS.items()}
        platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
        results = {}
        with TemporaryDirectory() as directory:
            for platform in platforms:
                folder = f"{platform}-{isa}"
                path = build / folder
                for suffix in (("",) if isa == "riscv64" else ("", "-sha")):
                    target = folder + suffix
                    library = path / f"libasm-crypto{suffix}.a"
                    archive = library.read_bytes()
                    store = (path / "p256.o").read_bytes()
                    member = (accelerated_object(archive, "p256.o", isa) if suffix else
                              archive_object(archive, "p256.o"))
                    require(member == store, f"{target}: p256.o differs from the archive")
                    export = "_" + ARCHIVE_ENTRY if platform == "macos" else ARCHIVE_ENTRY
                    probe = Path(directory) / target
                    relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    evidence = {
                        "archive_sha256": sha256(archive),
                        "object_sha256": sha256(store),
                        "archive_entry": archive_binding(platform, archive, store, export.encode(), "p256.o"),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "relink": inspect(probe, platform, isa, nm, expected, tables),
                    }
                    if platform != "macos":
                        runner = path / ("runner" + suffix + (".exe" if platform == "windows" else ""))
                        evidence["runner"] = {
                            **inspect(runner, platform, isa, nm, expected, tables),
                            "executable_sha256": sha256(runner.read_bytes()),
                        }
                    results[target] = evidence
        return results

    with ThreadPoolExecutor(max_workers=3) as pool:
        return {k: v for group in pool.map(check_isa, TARGETS) for k, v in group.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), indent=2, sort_keys=True))

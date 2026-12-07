#!/usr/bin/env python3
"""Extract the exact Ed25519 public-key call closure from linked runners."""

import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import archive_object, require
from check_bls_fp_neg_linked_images import elf_executable_bytes
from check_curve25519_sub_linked_images import symbol_bytes_macho, symbol_bytes_pe
from check_hmac_linked_images import read_images
from check_x25519_invert_linked_images import decode_call
from check_x25519_linked_images import chunks, direct_call, namespace
from check_x86_sha256_artifacts import archive_binding

ED25519 = "crypto_ed25519_"
SHA512 = "crypto_sha512"
ROUTINES = {
    **{ED25519 + name: "t" for name in (
        "expand", "point_mul", "point_add", "point_double", "point_encode", "fe_pow",
        "fe_add", "fe_sub", "fe_mul", "fe_freeze",
    )},
    ED25519 + "public_key": "T",
    SHA512: "T",
    **{SHA512 + suffix: kind for suffix, kind in (
        ("_init", "T"), ("_update", "T"), ("_final", "T"), ("_blocks", "t"),
    )},
}

MACHINES = {"x86_64": 62, "arm64": 183, "riscv64": 243}


CONSTANT_SITES = {
    "base_point": (ED25519 + "public_key", (0x29, 0x38, 0x2A)),
    "twice_curve_coefficient": (ED25519 + "point_add", (0x22B, 0x160, 0x144)),
    "inverse_exponent": (ED25519 + "point_encode", (0x18, 0x2C, 0x24)),
    "round_constants": (SHA512 + "_blocks", (0xAD, 0x7C, 0xEE)),
    "initial_hash": (SHA512 + "_init", (0, 0, 0)),
}


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def constant_address(isa, address, code, off):
    if isa == "x86_64":
        rex, opcode, modrm = code[off:off+3]
        require(rex in {0x48, 0x4C} and opcode == 0x8d and modrm & 0xC7 == 0x05, "expected RIP-relative LEA")
        return address + off + 7 + int.from_bytes(code[off+3:off+7], "little", signed=True)
    word = int.from_bytes(code[off:off+4], "little")
    if isa == "arm64":
        require(word & 0x9F000000 == 0x10000000, "expected ADR")
        imm = (((word >> 5) & 0x7FFFF) << 2) | ((word >> 29) & 3)
        return address + off + signed(imm, 21)
    following = int.from_bytes(code[off+4:off+8], "little")
    dest = (word >> 7) & 31
    require(word & 127 == 0x17 and following & 0x707F == 0x13 and
            (following >> 7) & 31 == dest and (following >> 15) & 31 == dest,
            "expected AUIPC and ADDI with the same destination")
    return address + off + signed(word >> 12, 20) * 4096 + signed(following >> 20, 12)


def expected_constants():
    def cube_root(x):
        lo, hi = 0, 1 << 68
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** 3 <= x:
                lo = mid
            else:
                hi = mid
        return lo

    primes = [n for n in range(2, 410) if all(n % d for d in range(2, isqrt(n) + 1))]
    require(len(primes) == 80, "wrong range of SHA-512 primes")
    p = 2 ** 255 - 19
    d = -121665 * pow(121666, -1, p) % p
    y = 4 * pow(5, -1, p) % p
    x_squared = (y*y - 1) * pow(d*y*y + 1, -1, p) % p
    x = pow(x_squared, (p + 3) // 8, p)
    if x*x % p != x_squared:
        x = x * pow(2, (p - 1) // 4, p) % p
    require(x*x % p == x_squared, "invalid Edwards base point")
    if x % 2:
        x = p - x
    mask = (1 << 64) - 1
    return {
        "base_point": b"".join(v.to_bytes(32, "little") for v in (x, y, 1, x*y % p)),
        "twice_curve_coefficient": (2*d % p).to_bytes(32, "little"),
        "inverse_exponent": (p - 2).to_bytes(32, "little"),
        "round_constants": b"".join((cube_root(n << 192) & mask).to_bytes(8, "little") for n in primes),
        "initial_hash": b"".join((isqrt(n << 128) & mask).to_bytes(8, "little") for n in primes[:8]),
    }


def capture_constants(isa, images, mapped_bytes):
    constants = {}
    expected = expected_constants()
    for name, (symbol, offsets) in CONSTANT_SITES.items():
        entry, code = images[symbol]
        off = offsets[list(MACHINES).index(isa)]
        address = constant_address(isa, entry, code, off)
        actual = mapped_bytes(address, len(expected[name]))
        require(actual == expected[name], f"{isa}: wrong {name} at {address:#x}")
        constants[name] = {"address": address, "load_site": entry + off, "bytes": actual.hex()}
    if isa == "arm64":
        count_sites = (
            (SHA512 + "_update", 132),
            (SHA512 + "_update", 284),
            (SHA512 + "_final", 100),
            (SHA512 + "_final", 160),
        )
        locations = []
        for symbol, offset in count_sites:
            entry, code = images[symbol]
            require(int.from_bytes(code[offset:offset + 4], "little") & 31 == 2,
                    f"{symbol}: singleton count literal must load x2")
            locations.append(constant_address(isa, entry, code, offset))
        address = locations[0]
        require(all(location == address for location in locations), "inconsistent singleton count targets")
        value = mapped_bytes(address, 8)
        require(value == (1).to_bytes(8, "little"), "invalid singleton count literal")
        constants["block_count"] = {"address": address, "bytes": value.hex()}
    return constants


def archived_symbols(archive_path, os_name):
    archive = archive_path.read_bytes()
    prefix = "_" if os_name == "macos" else ""
    bound = {}
    for member, globals_in_member in (
        ("ed25519.o", [ED25519 + "public_key"]),
        ("sha512.o", [SHA512] + [SHA512 + suffix for suffix in ("_init", "_update", "_final")]),
    ):
        object_bytes = archive_object(archive, member)
        bound[member] = {
            "sha256": hashlib.sha256(object_bytes).hexdigest(),
            "symbols": {
                symbol: archive_binding(os_name, archive, object_bytes,
                                        (prefix + symbol).encode("ascii"), member_name=member)
                for symbol in globals_in_member
            },
        }
    return {"archive_sha256": hashlib.sha256(archive).hexdigest(), "object_members": bound}


def capture(binary, isa, nm, models, os_name="linux"):
    native = {name: "_" + name if os_name == "macos" and kind == "T" else name
              for name, kind in ROUTINES.items()}
    if os_name == "linux":
        images = read_images(binary, nm, MACHINES[isa], 0, 0, {
            name: (name, kind) for name, kind in ROUTINES.items()
        }, extended={})

        def mapped_bytes(address, width):
            return elf_executable_bytes(binary, address, width)
    else:
        def read_symbol(name, width):
            kind = ROUTINES[name]
            if os_name == "macos":
                return symbol_bytes_macho(binary, isa, width, nm, native[name], symbol_kind=kind)
            machine = {"x86_64": 0x8664, "arm64": 0xAA64}[isa]
            return symbol_bytes_pe(binary, machine, width, nm, native[name], symbol_kind=kind)

        images = {name: read_symbol(name, sum(map(len, model[0]))) for name, model in models.items()}

        def mapped_bytes(address, width):
            # SHA constants follow the block compressor. Curve constants follow field subtraction.
            anchors = (SHA512 + "_blocks", ED25519 + "fe_sub")
            anchor = max((name for name in anchors if images[name][0] <= address),
                         key=lambda name: images[name][0])
            offset = address - images[anchor][0]
            return read_symbol(anchor, offset + width)[1][offset:offset+width]

    names_by_address = {address: name for name, (address, _) in images.items()}
    results = {}
    for name, (address, code) in images.items():
        instructions, expected_suffix = models[name]
        require(code == b"".join(instructions), f"{os_name}/{isa}: {name} differs from the Lean image")
        calls = {}
        offset = 0
        for instruction in instructions:
            if direct_call(instruction, isa):
                target = address + decode_call(isa, code, offset)
                require(target in names_by_address, f"{name}: call at {offset:#x} escapes closure")
                calls[offset] = names_by_address[target]
            offset += len(instruction)
        suffix = b""
        if isa == "riscv64" and len(instructions[-1]) == 2:
            suffix = elf_executable_bytes(binary, address + len(code), 2)
        require(suffix == expected_suffix, f"{name}: wrong fetch continuation bytes")
        results[name] = {
            "address": address, "size": len(code), "sha256": hashlib.sha256(code).hexdigest(),
            "fetch_suffix": suffix.hex(), "calls": calls,
        }
    reachable = {ED25519 + "public_key"}
    while True:
        called = {name for caller in reachable for name in results[caller]["calls"].values()}
        if called <= reachable:
            break
        reachable |= called
    require(reachable == ROUTINES.keys(), f"closure has unreachable symbols {ROUTINES.keys() - reachable}")
    return {
        "artifact_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "symbols": results,
        "constants": capture_constants(isa, images, mapped_bytes),
    }


ARCH = {"x86_64": "X86_64", "arm64": "ARM64", "riscv64": "RISCV64"}


def expected_models(root, isa, os_name):
    models = {}
    for module, prefix in (("SHA512CallerRebindImage", SHA512), ("Ed25519PublicKeyImage", ED25519)):
        source = (root / "lean/Models" / f"{module}.lean").read_text()
        body = namespace(source, ARCH[isa])
        for symbol in (name for name in ROUTINES if name.startswith(prefix)):
            if symbol == SHA512 + "_blocks":
                continue
            name = symbol.removeprefix(prefix).removeprefix("_") or "entry"
            instructions = chunks(body, name)
            patch = re.search(
                rf"^def {name}_{os_name}Sha512CallOffset : Nat := (\d+)\n"
                rf"def {name}_{os_name}Sha512Call : Array UInt8 := #\[([^\]]+)\]$",
                body, re.M,
            )
            if patch is not None:
                expected_offset = int(patch[1])
                replacement = bytes(int(word.strip(), 16) for word in patch[2].split(","))
                offset = 0
                for index, instruction in enumerate(instructions):
                    if offset == expected_offset:
                        require(len(instruction) == len(replacement) and direct_call(replacement, isa),
                                f"{symbol}: invalid platform-specific call")
                        instructions[index] = replacement
                        break
                    offset += len(instruction)
                else:
                    raise ValueError(f"{symbol}: call patch does not align with an instruction")
            suffix = re.search(rf"^def {name}FetchSuffix : BitVec 16 := 0x([a-f0-9]{{4}})#16$", body, re.M)
            models[symbol] = instructions, int(suffix[1], 16).to_bytes(2, "little") if suffix else b""
    blocks = (root / "lean/Models/SHA512BlocksImage.lean").read_text()
    suffix = b""
    if isa == "riscv64":
        suffix_source = re.search(r"^def RISCV64FetchSuffix : Array UInt8 := #\[([^\]]+)\]$", blocks, re.M)
        require(suffix_source is not None, "missing RISC-V SHA-512 block fetch suffix")
        suffix = bytes(int(word.strip(), 16) for word in suffix_source[1].split(","))
    models[SHA512 + "_blocks"] = chunks(blocks, ARCH[isa]), suffix
    return models


ROOT = Path(__file__).resolve().parents[2]
ENTRY = ED25519 + "public_key"
PROFILE_NAMES = {
    "linux-x86_64": "x86Unix",
    "macos-x86_64": "x86Unix",
    "windows-x86_64": "x86Windows",
    "linux-arm64": "armUnix",
    "macos-arm64": "armUnix",
    "windows-arm64": "armWindows",
    "linux-riscv64": "rvLinux",
}
SYMBOL_CONSTRUCTORS = {
    ENTRY: "publicKey",
    ED25519 + "expand": "expand",
    ED25519 + "point_mul": "pointMul",
    ED25519 + "point_add": "pointAdd",
    ED25519 + "point_double": "pointDouble",
    ED25519 + "point_encode": "pointEncode",
    ED25519 + "fe_pow": "fieldPower",
    ED25519 + "fe_freeze": "fieldFreeze",
    ED25519 + "fe_mul": "fieldMul",
    ED25519 + "fe_add": "fieldAdd",
    ED25519 + "fe_sub": "fieldSub",
    SHA512: "sha512",
    SHA512 + "_init": "shaInit",
    SHA512 + "_update": "shaUpdate",
    SHA512 + "_final": "shaFinal",
    SHA512 + "_blocks": "shaBlocks",
}
LITERAL_CONSTRUCTORS = {
    "base_point": "basePoint",
    "twice_curve_coefficient": "twiceCoefficient",
    "inverse_exponent": "exponent",
    "round_constants": "roundConstants",
    "initial_hash": "initialHash",
    "block_count": "blockCount",
}


def linked_extents(source, definition):
    match = re.search(rf"^def {definition} [^\n]+\n((?:  \| [^\n]+\n)+)", source, re.M)
    require(match is not None, f"missing Lean definition {definition}")
    extents = {}
    for row in match[1].splitlines():
        cases, value = row.split(" => ")
        extent = re.fullmatch(r"\((-?\d+)#64, (\d+)\)", value)
        require(extent is not None, f"invalid Lean extent {row!r}")
        for case in cases.split("|")[1:]:
            key = re.fullmatch(r"\.(\w+), \.(\w+)", case.strip())
            require(key is not None and key.groups() not in extents, f"invalid Lean extent case {case!r}")
            extents[key.groups()] = tuple(map(int, extent.groups()))
    return extents


def check_layout(report, root):
    layout = (root / "lean/Proofs/Ed25519PublicKey/LinkedScope.lean").read_text()
    routines = linked_extents(layout, "routineExtent")
    literals = linked_extents(layout, "literalExtent")
    for target, record in report.items():
        profile = PROFILE_NAMES[target]
        base = record["symbols"][ENTRY]["address"]
        for symbol, row in record["symbols"].items():
            actual = row["address"] - base, row["size"] + len(bytes.fromhex(row["fetch_suffix"]))
            require(actual == routines[profile, SYMBOL_CONSTRUCTORS[symbol]],
                    f"{target}: wrong layout for {symbol}: {actual}")
        for name, row in record["constants"].items():
            actual = row["address"] - base, len(bytes.fromhex(row["bytes"]))
            require(actual == literals[profile, LITERAL_CONSTRUCTORS[name]],
                    f"{target}: wrong layout for {name}: {actual}")


def check(build, nm, root=ROOT, *, linker="ld64.lld"):
    report = {}
    with TemporaryDirectory() as scratch:
        for isa in MACHINES:
            linux = capture(build / f"linux-{isa}" / "runner", isa, nm, expected_models(root, isa, "linux"))
            linux.update(archived_symbols(build / f"linux-{isa}" / "libasm-crypto.a", "linux"))
            report[f"linux-{isa}"] = linux
            if isa == "riscv64":
                continue
            for os_name in ("macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                archive = directory / "libasm-crypto.a"
                binary = directory / ("runner.exe" if os_name == "windows" else "runner")
                if os_name == "macos" and not binary.is_file():
                    binary = Path(scratch) / target
                    public = "_" + ED25519 + "public_key"
                    subprocess.run([
                        linker, "-arch", isa, *([] if Path(linker).name == "ld64.lld" else ["-static"]), "-platform_version", "macos", "12.0", "12.0",
                        "-no_uuid", "-e", public, "-u", public, "-o", binary, archive,
                    ], check=True, capture_output=True)
                models = expected_models(root, isa, os_name)
                report[target] = capture(binary, isa, nm, models, os_name)
                report[target].update(archived_symbols(archive, os_name))
    check_layout(report, root)
    checked = {}
    for target, record in report.items():
        entry = dict(record["symbols"][ENTRY])
        member = record["object_members"]["ed25519.o"]
        checked[target] = {
            "archive_sha256": record["archive_sha256"],
            "linked_artifact_sha256": record["artifact_sha256"],
            "routines": {ENTRY: {
                **entry,
                "instruction_sha256": entry["sha256"],
                "archive_entry": member["symbols"][ENTRY],
                "object_sha256": member["sha256"],
                "callee_images": {name: row
                                  for name, row in record["symbols"].items() if name != ENTRY},
                "literal_pools": record["constants"],
                "object_members": record["object_members"],
            }},
        }
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--linker", default="ld64.lld")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, args.root, linker=args.linker),
                     indent=2, sort_keys=True))

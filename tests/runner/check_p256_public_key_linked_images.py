"""Bind P-256 public-key entry instructions, nested calls, and scalar and generator literals."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import archive_object, require
from check_bls_fp6_neg_linked_images import region, relink
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_modular_add_linked_images import TARGETS, source_bytes
from check_p256_point_affine_linked_images import check as affine_artifacts, literal_address
from check_p256_point_load_linked_images import constants
from check_p256_point_mul_linked_images import check as multiply_artifacts
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_x25519_invert_linked_images import decode_call
from check_x86_sha256_artifacts import archive_binding

ENTRY = "crypto_p256_public_key"
LITERAL_REGISTERS = {
    "arm64": (17, 17, 17),
    "x86_64": (b"\x48\x8d\x15",) * 3,
    "riscv64": (30, 6, 6),
}


def natural(source, key):
    match = re.search(rf"^def {key} : Nat := ([0-9]+)$", source, re.M)
    require(match is not None, f"Missing public-key model declaration {key}")
    return int(match[1])


def scalar_and_generator(root):
    ref = (root / "lean/Reference/P256PublicKey.lean").read_text()
    order = int(re.search(r"def order : Nat :=\s*0x([0-9a-f]+)", ref)[1], 16)
    coordinates = [int(value, 16) for value in re.findall(r"Montgomery.ofFin 0x([0-9a-f]+)", ref)]
    require(len(coordinates) == 2, "The P-256 generator must specify two affine coordinates")
    modulus, _ = constants(root)
    prime = int.from_bytes(modulus[:32], "little")
    montgomery = b"".join(((coordinate << 256) % prime).to_bytes(32, "little") for coordinate in coordinates)
    return order.to_bytes(32, "little"), montgomery, modulus[:72]


def public_entry(path, platform, nm, width, *, symbol=ENTRY):
    elf = platform == "linux"
    records = subprocess.check_output([nm, *(['-S'] if elf else []), '-n', path], text=True)
    candidates = [line.split() for line in records.splitlines()]
    found = [row for row in candidates if len(row) == (4 if elf else 3)
             and row[-1].removeprefix("_") == symbol]
    require(len(found) == 1 and found[0][-2] == "T", f"{path}: expected one exported {symbol}")
    if elf:
        require(int(found[0][1], 16) == width, f"{path}: public-key function extent differs")
    return int(found[0][0], 16)


def inspect(path, platform, isa, nm, expected, layout, literals):
    def read(address, count):
        if platform == "linux":
            return elf_executable_bytes(path, address, count)
        if platform == "macos":
            return macho_code_at(path, isa, address, count, leaf=ENTRY)
        return pe_code_at(path, isa, address, count, leaf=ENTRY)

    entries = {}
    for symbol, image in expected.items():
        if symbol == ENTRY:
            entries[symbol] = public_entry(path, platform, nm, len(image))
            actual = read(entries[symbol], len(image))
        else:
            entries[symbol], actual = region(platform, path, isa, symbol, len(image), nm)
        require(actual == image, f"{path}: {symbol} differs from the Lean image")
    base = entries[ENTRY]
    code = expected[ENTRY]
    for child in ("mul", "affine"):
        symbol = f"crypto_p256_point_{child}"
        site = natural(layout, f"{child}Site")
        target = natural(layout, f"{child}Target")
        require(decode_call(isa, code, site) == target and base + target == entries[symbol],
                f"{path}: mismatched direct call to {symbol}")
    literal_digests = {}
    for name, register, data in zip(("order", "generator", "unit"), LITERAL_REGISTERS[isa], literals):
        site = natural(layout, f"{name}Site")
        require(read(literal_address(isa, code, base, site, register), len(data)) == data,
                f"{path}: {name} literal bytes differ")
        literal_digests[name] = sha256(data)
    return {"entries": entries, "code_sha256": {key: sha256(value) for key, value in expected.items()},
            "literal_sha256": literal_digests}


def check(build, nm, root):
    children = {"crypto_p256_point_mul": "P256PointMulImage", "crypto_p256_point_affine": "P256PointAffineImage"}
    models = {symbol: (root / f"lean/Models/{model}.lean").read_text()
              for symbol, model in {ENTRY: "P256PublicKeyImage", **children}.items()}
    literals = scalar_and_generator(root)
    multiplication = multiply_artifacts(build, nm, root)
    affine = affine_artifacts(build, nm, root)
    evidence = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, _) in TARGETS.items():
            model = models[ENTRY].split(f"namespace Crypto.P256.PublicKeyImage.{namespace}\n", 1)[1]
            layout = model.split(f"end Crypto.P256.PublicKeyImage.{namespace}", 1)[0]
            expected = {symbol: source_bytes(text, namespace) for symbol, text in models.items()}
            for platform in (("linux",) if isa == "riscv64" else ("linux", "macos", "windows")):
                target = f"{platform}-{isa}"
                package = build / target
                library = package / "libasm-crypto.a"
                archive = library.read_bytes()
                obj = (package / "p256.o").read_bytes()
                require(archive_object(archive, "p256.o") == obj, f"{target}: archive member differs")
                export = "_" + ENTRY if platform == "macos" else ENTRY
                probe = Path(temporary) / target
                relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                record = {
                    "archive_sha256": sha256(archive),
                    "object_sha256": sha256(obj),
                    "archive_entry": archive_binding(platform, archive, obj, export.encode(), "p256.o"),
                    "relink": inspect(probe, platform, isa, nm, expected, layout, literals),
                    "multiply": multiplication[target],
                    "affine": affine[target],
                }
                if platform != "macos":
                    runner = package / ("runner.exe" if platform == "windows" else "runner")
                    record["runner"] = {
                        **inspect(runner, platform, isa, nm, expected, layout, literals),
                        "executable_sha256": sha256(runner.read_bytes()),
                    }
                evidence[target] = record
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.nm, ROOT), indent=2, sort_keys=True))

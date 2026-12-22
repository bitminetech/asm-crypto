"""Check linked P-256 ECDH, the three child calls and the scalar limit."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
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
from check_x25519_invert_linked_images import decode_call
from check_x86_sha256_artifacts import archive_binding

from check_p256_point_load_linked_images import check as load_artifacts
from check_p256_point_mul_linked_images import check as multiply_artifacts
from check_p256_point_affine_linked_images import check as affine_artifacts, literal_address
from check_p256_public_key_linked_images import natural, public_entry, scalar_and_generator

ENTRY = "crypto_p256_ecdh"
MODELS = {
    ENTRY: "P256ECDHImage",
    "crypto_p256_point_load": "P256PointLoadImage",
    "crypto_p256_point_mul": "P256PointMulImage",
    "crypto_p256_point_affine": "P256PointAffineImage",
}
ORDER_REGISTER = {"arm64": 17, "x86_64": bytes.fromhex("48 8d 15"), "riscv64": 30}


def model(isa, root):
    namespace, _ = TARGETS[isa]
    models = {symbol: (root / f"lean/Models/{name}.lean").read_text() for symbol, name in MODELS.items()}
    layout = models[ENTRY].split(f"namespace Crypto.P256.ECDHImage.{namespace}\n", 1)[1].split(
        f"end Crypto.P256.ECDHImage.{namespace}", 1)[0]
    expected = {symbol: source_bytes(text, namespace) for symbol, text in models.items()}
    return expected, layout, scalar_and_generator(root)[0]


def inspect(path, platform, isa, nm, expected, layout, order):
    def read(address, count):
        if platform == "linux":
            return elf_executable_bytes(path, address, count)
        if platform == "macos":
            return macho_code_at(path, isa, address, count, leaf=ENTRY)
        return pe_code_at(path, isa, address, count, leaf=ENTRY)

    entries = {}
    for symbol, image in expected.items():
        if symbol == ENTRY:
            entries[symbol] = public_entry(path, platform, nm, len(image), symbol=ENTRY)
            actual = read(entries[symbol], len(image))
        else:
            entries[symbol], actual = region(platform, path, isa, symbol, len(image), nm)
        require(actual == image, f"{path}: {symbol} differs from the Lean image")
    suffixes = {}
    if isa == "riscv64":
        for symbol, image in expected.items():
            suffix = read(entries[symbol] + len(image), 2).hex()
            wanted = "0100" if symbol == "crypto_p256_point_load" else "1300"
            require(suffix == wanted, f"{path}: {symbol} return fetch suffix differs")
            suffixes[symbol] = suffix
    base = entries[ENTRY]
    code = expected[ENTRY]
    for child in ("load", "mul", "affine"):
        symbol = f"crypto_p256_point_{child}"
        site = natural(layout, f"{child}Site")
        target = natural(layout, f"{child}Target")
        require(decode_call(isa, code, site) == target and base + target == entries[symbol],
                f"{path}: mismatched direct call to {symbol}")
    offset = natural(layout, "orderSite")
    address = literal_address(isa, code, base, offset, ORDER_REGISTER[isa])
    require(read(address, len(order)) == order, f"{path}: order literal differs")
    return {"entries": entries, "fetch_suffixes": suffixes, "order": address, "order_sha256": sha256(order),
            "code_sha256": {key: sha256(value) for key, value in expected.items()}}


def check(build, nm, root):
    loads = load_artifacts(build, nm, root)
    products = multiply_artifacts(build, nm, root, all_profiles=True)
    affine = affine_artifacts(build, nm, root, all_profiles=True)

    def check_isa(isa):
        args = model(isa, root)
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
                    export = "_" + ENTRY if platform == "macos" else ENTRY
                    probe = Path(directory) / target
                    relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    evidence = {
                        "archive_sha256": sha256(archive),
                        "object_sha256": sha256(store),
                        "archive_entry": archive_binding(platform, archive, store, export.encode(), "p256.o"),
                        "relink_sha256": sha256(probe.read_bytes()),
                        "relink": inspect(probe, platform, isa, nm, *args),
                    }
                    if platform != "macos":
                        runner = path / ("runner" + suffix + (".exe" if platform == "windows" else ""))
                        evidence["runner"] = {
                            **inspect(runner, platform, isa, nm, *args),
                            "executable_sha256": sha256(runner.read_bytes()),
                        }
                    for key, child in (("load", loads[target]), ("multiply", products[target]),
                                       ("affine", affine[target])):
                        require(child["object_sha256"] == evidence["object_sha256"],
                                f"{target}: mismatched {key} object")
                        evidence[key] = child
                    results[target] = evidence
        return results

    with ThreadPoolExecutor(max_workers=3) as pool:
        return {k: v for group in pool.map(check_isa, TARGETS) for k, v in group.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), indent=2, sort_keys=True))

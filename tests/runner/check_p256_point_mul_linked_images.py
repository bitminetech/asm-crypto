"""Bind linked P-256 scalar multiplication, point and field images and literals."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_arm64_artifacts import require
from check_p256_point_mul_callers import SITES as CALLERS, check as check_callers
from p256_profile_images import packages
from check_bls_fp6_neg_linked_images import region, relink
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_modular_add_linked_images import TARGETS, source_bytes
from check_p256_point_load_linked_images import constants
from check_p256_point_affine_linked_images import literal_address
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_x25519_invert_linked_images import decode_call
from check_x86_sha256_artifacts import archive_binding

ENTRY = "crypto_p256_point_mul"
EXPORT = "crypto_p256_ecdh"
MODELS = {
    ENTRY: "P256PointMulImage",
    "crypto_p256_point_add": "P256PointAddImage",
    "crypto_p256_point_double": "P256PointDoubleImage",
    "crypto_p256_mod_mul": "Ed25519ScalarMulImage",
    "crypto_p256_mod_add": "Ed25519ScalarAddImage",
    "crypto_p256_mod_sub": "Secp256k1ModSubImage",
}
LITERAL = {"arm64": (40, 28), "x86_64": (23, b"\x4c\x8d\x3d"), "riscv64": (32, 27)}


FETCH_SUFFIX = dict(zip(MODELS, ("1300", "6571", "1300", "1300", "1300", "0100")))

def definition(source, key, kind, pattern):
    match = re.search(rf"^def {key} : {kind} := {pattern}$", source, re.MULTILINE)
    require(match is not None, f"Missing P-256 point image definition {key}")
    return match[1]


def inspect(path, platform, isa, nm, expected, layout, table_bytes):
    entries = {}
    for symbol, image in expected.items():
        entries[symbol], code = region(platform, path, isa, symbol, len(image), nm)
        require(code == image, f"{path}: {symbol} differs from the Lean image")
        if isa == "riscv64":
            tail = elf_executable_bytes(path, entries[symbol] + len(image), 2)
            require(tail.hex() == FETCH_SUFFIX[symbol], f"{path}: {symbol} fetch suffix differs")
    require(check_callers(path, platform, isa, entries[ENTRY]) == 5, "missing P-256 scalar callers")

    def read(address, count):
        if platform == "linux":
            return elf_executable_bytes(path, address, count)
        if platform == "macos":
            return macho_code_at(path, isa, address, count, leaf=ENTRY)
        return pe_code_at(path, isa, address, count, leaf=ENTRY)

    edges = {}
    for origin, calls, literals in layout:
        base = entries[origin]
        code = expected[origin]
        edges[origin] = {}
        for site, callee, displacement in calls:
            relative = decode_call(isa, code, site)
            require(base + relative == entries[callee] and (displacement is None or relative == displacement),
                    f"{path}: {origin} does not call {callee} at the recorded location")
            edges[origin][site] = relative
        for site, register, table in literals:
            address = literal_address(isa, code, base, site, register)
            require(read(address, len(table)) == table, f"{path}: {origin} literal differs")
    return {
        "entry": entries[ENTRY],
        "callers": CALLERS[isa],
        **({"fetch_suffix": FETCH_SUFFIX} if isa == "riscv64" else {}),
        "code_sha256": {symbol: sha256(image) for symbol, image in expected.items()},
        "calls": edges,
        "constant_sha256": [sha256(table) for table in table_bytes],
    }


def check(build, nm, root, *, all_profiles=False):
    results = {}
    modulus, coefficient = constants(root)
    tables = modulus, coefficient
    models = {symbol: (root / f"lean/Models/{model}.lean").read_text() for symbol, model in MODELS.items()}
    schedules = {
        term.lower(): re.findall(r"⟨\.(mul|add|sub),",
                                 (root / f"lean/Proofs/P256Point{term}/ScheduleLayout.lean").read_text())
        for term in ("Add", "Double")
    }
    require({kind: len(calls) for kind, calls in schedules.items()} == {"add": 43, "double": 34},
            "Unexpected P-256 point child schedule lengths")
    with TemporaryDirectory() as directory:
        for isa, (namespace, _) in TARGETS.items():
            expected = {symbol: source_bytes(model, namespace) for symbol, model in models.items()}
            layouts = {}
            for kind in ("mul", "add", "double"):
                symbol = f"crypto_p256_point_{kind}"
                name = f"Crypto.P256.Point{kind.capitalize()}Image.{namespace}"
                layouts[kind] = models[symbol].split(f"namespace {name}\n", 1)[1].split(f"end {name}", 1)[0]
            parent = [
                (int(definition(layouts["mul"], kind + "Site", "Nat", r"([0-9]+)")),
                 f"crypto_p256_point_{kind}",
                 int(definition(layouts["mul"], kind + "Target", "Nat", r"([0-9]+)")))
                for kind in ("double", "add")
            ]
            site, register = LITERAL[isa]
            layout = [(ENTRY, parent, [(site, register, modulus)])]
            for kind, callees in schedules.items():
                image = layouts[kind]
                sites = definition(image, "callSites", "List Nat", r"\[([0-9, ]+)\]")
                sites = [int(site) for site in sites.split(",")]
                literal_sites = definition(image, "literalSites", "List Nat", r"\[([0-9, ]+)\]")
                literal_sites = [int(site) for site in literal_sites.split(",")]
                registers = {"arm64": (28, 27), "riscv64": (27, 26),
                             "x86_64": (b"\x4c\x8d\x3d", b"\x4c\x8d\x35")}[isa]
                require(len(sites) == len(callees) and len(literal_sites) == len(registers),
                        f"{isa}: P-256 point {kind} image layout differs")
                layout.append((f"crypto_p256_point_{kind}",
                               [(site, f"crypto_p256_mod_{callee}", None) for site, callee in zip(sites, callees)],
                               list(zip(literal_sites, registers, (modulus, coefficient)))))
            for platform, target, library, archive, store, runner in packages(build, isa, all_profiles):
                export = "_" + EXPORT if platform == "macos" else EXPORT
                probe = Path(directory) / target
                relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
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

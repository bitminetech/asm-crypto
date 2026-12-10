#!/usr/bin/env python3
"""Check all linked standard G1 scalar images and their verified G1 children."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_add_standard_images as addition
import check_bls_fp6_neg_linked_images as common
import check_bls_fp_sub_linked_images as field
from check_bls_fp12_cyclotomic_square_linked_images import calls

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"x86_64": 707, "arm64": 456, "riscv64": 244}
MODEL = "lean/Models/BlsG1MulProfileImage.lean"
INFINITY_MODEL = "lean/Models/BlsG1MulInfinity.lean"
ONE = (0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba,
       0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493)
INFINITY = struct.pack("<12Q", *(ONE + ONE)) + bytes(48)


def inspect(path, os_name, isa, nm):
    entry, raw = common.region(os_name, path, isa, "crypto_bls_g1_mul", SIZES[isa], nm)
    chunks = field.chunks(path, entry, raw, isa, "llvm-objdump")
    rows = (row.split() for row in subprocess.check_output([nm, str(path)], text=True).splitlines())
    names = {"crypto_bls_g1_add", "crypto_bls_g1_double"}
    targets = {r[-1].removeprefix("_"): int(r[0], 16) for r in rows
               if len(r) >= 3 and r[-1].removeprefix("_") in names}
    if set(targets) != names:
        raise ValueError(f"{path}: missing child symbol")
    branches = calls(chunks, entry, isa)
    if [dest for _, dest in branches] != [targets["crypto_bls_g1_double"], targets["crypto_bls_g1_add"], targets["crypto_bls_g1_add"]]:
        raise ValueError(f"{path}: wrong child call targets")
    literal = None
    if isa == "riscv64":
        # AUIPC/ADDI at the fixed setup sites load the read-only infinity literal.
        auipc, addi = struct.unpack_from("<II", raw, 0x2a)
        if auipc & 0xfff != 0xa97 or addi & 0xfffff != 0xa8a93:
            raise ValueError(f"{path}: unexpected infinity address setup")
        hi = field.signed(auipc >> 12, 20) * 4096
        lo = field.signed(addi >> 20, 12)
        address = entry + 0x2a + hi + lo
        if field.elf_executable_bytes(path, address, 144) != INFINITY:
            raise ValueError(f"{path}: invalid infinity literal")
        literal = address - entry
    return chunks, tuple(off for off, _ in branches), tuple(targets[n] - entry for n in ("crypto_bls_g1_double", "crypto_bls_g1_add")), literal


def source(images):
    lines = ["namespace Crypto.BlsG1MulProfileImage", ""]
    for key, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literal = images[key]
        lines += [f"def {tag}Calls : List Nat := {list(sites)}", f"def {tag}DoubleDelta : Int := {deltas[0]}", f"def {tag}AddDelta : Int := {deltas[1]}"]
        if literal is not None:
            lines.append(f"def {tag}InfinityDelta : Int := {literal}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{b:02x}" for b in chunk) + "]," for chunk in code)
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsG1MulProfileImage", ""])


def check(build, nm, root, *, generate=False):
    build, root = Path(build), Path(root)
    child = addition.check(build, nm, root)
    model = root / MODEL
    infinity_model = root / INFINITY_MODEL
    images, report = {}, {}
    with TemporaryDirectory() as tmp:
        for isa in ("x86_64", "arm64", "riscv64"):
            for fast in ((False,) if isa == "riscv64" else (False, True)):
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    profile = f"{os_name}-{isa}" + ("-sha" if fast else "")
                    folder = build / f"{os_name}-{isa}"
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    probe = Path(tmp) / profile
                    export = ("_" if os_name == "macos" else "") + "crypto_bls_sk_to_pk"
                    common.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    image = inspect(probe, os_name, isa, nm)
                    key = isa + ("-adx" if isa == "x86_64" and fast else "")
                    if images.setdefault(key, image) != image:
                        raise ValueError(f"{profile}: scalar image differs")
                    if os_name != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if os_name == "windows" else ""))
                        if inspect(runner, os_name, isa, nm) != image:
                            raise ValueError(f"{profile}: runner scalar differs")
                    report[profile] = {"scalar_sha256": hashlib.sha256(b"".join(image[0])).hexdigest(),
                                       "call_sites": image[1], "callee_deltas": image[2],
                                       "infinity_delta": image[3], "children": child[profile]}
    if len(report) != 13 or report.keys() != child.keys():
        raise ValueError("unexpected profile count")
    generated = source(images)
    infinity_source = ("namespace Crypto.BlsG1MulProfileImage\n\n"
                       "def riscvInfinityBytes : Array UInt8 := #[\n  " +
                       ", ".join(f"0x{byte:02x}" for byte in INFINITY) +
                       "\n]\n\nend Crypto.BlsG1MulProfileImage\n")
    if generate:
        model.write_text(generated)
        infinity_model.write_text(infinity_source)
    elif model.read_text() != generated:
        raise ValueError("checked scalar profile image differs")
    if infinity_model.read_text() != infinity_source:
        raise ValueError("checked infinity literal model differs")
    return report

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(ROOT / "build", "llvm-nm", ROOT, generate=args.generate), sort_keys=True))

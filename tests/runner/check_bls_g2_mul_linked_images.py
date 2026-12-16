#!/usr/bin/env python3
"""Check all linked standard G2 scalar images and their verified G2 children."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_add_linked_images as addition
import check_bls_fp6_neg_linked_images as common
import check_bls_fp_sub_linked_images as field
from check_bls_fp12_cyclotomic_square_linked_images import calls

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"x86_64": 1105, "arm64": 576, "riscv64": 290}
MODEL = "lean/Models/BlsG2MulProfileImage.lean"
INFINITY_MODEL = "lean/Models/BlsG2MulInfinity.lean"
ONE = (0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba,
       0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493)
INFINITY = (struct.pack("<6Q", *ONE) + bytes(48)) * 2 + bytes(96)


def inspect(path, os_name, isa, nm, children):
    for dependency, receipt in ((addition, children), (addition.double, children[addition.double.LEAF])):
        _, body = common.region(os_name, path, isa, dependency.LEAF, dependency.SIZES[isa], nm)
        if hashlib.sha256(body).hexdigest() != receipt["code_sha256"]:
            raise ValueError(f"{path}: {dependency.LEAF} differs")
    entry, raw = common.region(os_name, path, isa, "crypto_bls_g2_mul", SIZES[isa], nm)
    chunks = field.chunks(path, entry, raw, isa, "llvm-objdump")
    rows = (row.split() for row in subprocess.check_output([nm, str(path)], text=True).splitlines())
    names = {"crypto_bls_g2_add", "crypto_bls_g2_double"}
    targets = {r[-1].removeprefix("_"): int(r[0], 16) for r in rows
               if len(r) >= 3 and r[-1].removeprefix("_") in names}
    if set(targets) != names:
        raise ValueError(f"{path}: missing child symbol")
    branches = calls(chunks, entry, isa)
    if [dest for _, dest in branches] != [targets["crypto_bls_g2_double"], targets["crypto_bls_g2_add"], targets["crypto_bls_g2_add"]]:
        raise ValueError(f"{path}: wrong child call targets")
    literal = None
    if isa == "riscv64":
        # AUIPC/ADDI at the fixed setup sites load the read-only infinity literal.
        auipc, addi = struct.unpack_from("<II", raw, 0x3e)
        if auipc & 0xfff != 0xa97 or addi & 0xfffff != 0xa8a93:
            raise ValueError(f"{path}: unexpected infinity address setup")
        hi = field.signed(auipc >> 12, 20) * 4096
        lo = field.signed(addi >> 20, 12)
        address = entry + 0x3e + hi + lo
        if field.elf_executable_bytes(path, address, 288) != INFINITY:
            raise ValueError(f"{path}: invalid infinity literal")
        literal = address - entry
        if field.elf_executable_bytes(path, entry + len(raw), 2) != bytes.fromhex("0100"):
            raise ValueError(f"{path}: G2 compressed return fetch suffix differs")
    else:
        starts = ((44, 96, 188, 240, 396, 448) if isa == "arm64" else
                  (26, 132, 344, 457, 755, 868))
        bases = {addition.literal_address(isa, raw, entry, offset, addition.REGISTER[isa])
                 for offset in starts}
        if len(bases) != 1:
            raise ValueError(f"{path}: inconsistent G2 infinity addresses")
        address = bases.pop() + (56 if isa == "arm64" else 0)
        if os_name == "linux":
            data = field.elf_executable_bytes(path, address, 48)
        else:
            read = addition.macho_code_at if os_name == "macos" else addition.pe_code_at
            data = read(path, isa, address, 48, leaf="Montgomery one")
        if data != struct.pack("<6Q", *ONE):
            raise ValueError(f"{path}: invalid Montgomery one")
        literal = address - entry
    return chunks, tuple(off for off, _ in branches), tuple(targets[n] - entry for n in ("crypto_bls_g2_double", "crypto_bls_g2_add")), literal


def source(images):
    lines = ["namespace Crypto.BlsG2MulProfileImage", ""]
    for key, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literal = images[key]
        lines += [f"def {tag}Calls : List Nat := {list(sites)}", f"def {tag}DoubleDelta : Int := {deltas[0]}", f"def {tag}AddDelta : Int := {deltas[1]}"]
        name = "Infinity" if key == "riscv64" else "One"
        lines.append(f"def {tag}{name}Delta : Int := {literal}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{b:02x}" for b in chunk) + "]," for chunk in code)
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsG2MulProfileImage", ""])


def check(build, nm, root, *, generate=False):
    build, root = Path(build), Path(root)
    child = addition.check(build, nm, root)
    model = root / MODEL
    infinity_model = root / INFINITY_MODEL
    def lane(isa):
        images, report = {}, {}
        with TemporaryDirectory(prefix="g2-mul-") as tmp:
            for fast in ([False] if isa == "riscv64" else [False, True]):
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    profile = f"{os_name}-{isa}" + ("-sha" if fast else "")
                    folder = build / f"{os_name}-{isa}"
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    probe = Path(tmp) / profile
                    export = ("_" if os_name == "macos" else "") + addition.EXPORTED
                    common.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    if hashlib.sha256(archive.read_bytes()).hexdigest() != child[profile]["archive_sha256"]:
                        raise ValueError(f"{profile}: child archive differs")
                    image = inspect(probe, os_name, isa, nm, child[profile])
                    key = isa + ("-adx" if isa == "x86_64" and fast else "")
                    if images.setdefault(key, image) != image:
                        raise ValueError(f"{profile}: scalar image differs")
                    if os_name != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if os_name == "windows" else ""))
                        if inspect(runner, os_name, isa, nm, child[profile]) != image:
                            raise ValueError(f"{profile}: runner scalar differs")
                        if hashlib.sha256(runner.read_bytes()).hexdigest() != child[profile]["runner_sha256"]:
                            raise ValueError(f"{profile}: child runner differs")
                    report[profile] = {"scalar_sha256": hashlib.sha256(b"".join(image[0])).hexdigest(),
                                       "call_sites": image[1], "callee_deltas": image[2],
                                       "literal_delta": image[3], "children": child[profile],
                                       "return_fetch_suffix": "0100" if isa == "riscv64" else ""}
        return images, report

    images, report = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for models, receipts in pool.map(lane, SIZES):
            images.update(models)
            report.update(receipts)
    if len(report) != 13 or report.keys() != child.keys():
        raise ValueError("unexpected profile count")
    generated = source(images)
    infinity_source = ("namespace Crypto.BlsG2MulProfileImage\n\n"
                       "def riscvInfinityBytes : Array UInt8 := #[\n  " +
                       ", ".join(f"0x{byte:02x}" for byte in INFINITY) +
                       "\n]\n\nend Crypto.BlsG2MulProfileImage\n")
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
    p.add_argument("--build", type=Path, default=ROOT / "build")
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))

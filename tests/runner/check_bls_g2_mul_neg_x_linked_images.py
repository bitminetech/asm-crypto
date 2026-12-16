#!/usr/bin/env python3
"""Check all linked standard G2 signed-parameter images and their verified G2 children."""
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
import check_bls_g2_mul_linked_images as multiply
import check_bls_g2_neg_linked_images as negate
from check_p256_point_affine_linked_images import literal_address
import check_bls_fp6_neg_linked_images as common
import check_bls_fp_sub_linked_images as field
from check_bls_fp12_cyclotomic_square_linked_images import calls

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"x86_64": 61, "arm64": 88, "riscv64": 80}
MODEL = "lean/Models/BlsG2MulNegXImage.lean"
PARAMETER = (0xd201000000010000).to_bytes(32, "little")
SUFFIX = bytes.fromhex("5971")
LEAF = "crypto_bls_g2_mul_neg_x"


def inspect(path, os_name, isa, nm, children):
    for name, size, digest in (
            ("crypto_bls_g2_mul", multiply.SIZES[isa], children["multiply"]["scalar_sha256"]),
            (negate.G2, negate.LAYOUT[isa][0], children["negate"]["code_sha256"])):
        _, body = common.region(os_name, path, isa, name, size, nm)
        if hashlib.sha256(body).hexdigest() != digest:
            raise ValueError(f"{path}: {name} differs")
    entry, raw = common.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    chunks = field.chunks(path, entry, raw, isa, "llvm-objdump")
    rows = (row.split() for row in subprocess.check_output([nm, str(path)], text=True).splitlines())
    names = {"crypto_bls_g2_mul", negate.G2}
    targets = {r[-1].removeprefix("_"): int(r[0], 16) for r in rows
               if len(r) >= 3 and r[-1].removeprefix("_") in names}
    if set(targets) != names:
        raise ValueError(f"{path}: missing child symbol")
    branches = calls(chunks, entry, isa)
    if [dest for _, dest in branches] != [targets["crypto_bls_g2_mul"], targets[negate.G2]]:
        raise ValueError(f"{path}: wrong child call targets")
    site, register = {"arm64": (36, 1), "x86_64": (20, bytes.fromhex("488d35")),
                      "riscv64": (30, 11)}[isa]
    address = literal_address(isa, raw, entry, site, register)
    if address % 8:
        raise ValueError(f"{path}: misaligned BLS parameter")
    if isa == "riscv64":
        mul, neg = children["multiply"], children["negate"]
        add = mul["children"]
        double = add["crypto_bls_g2_double"]
        fp2 = double["crypto_bls_fp2_mul"]
        mul_base, neg_base = targets["crypto_bls_g2_mul"], targets[negate.G2]
        add_base = mul_base + mul["callee_deltas"][1]
        double_base = add_base + add["callee_deltas"][-1]
        fp2_base = double_base + double["callee_deltas"][-1]
        coefficient = neg["callee_receipt"]
        pools = [mul_base + mul["literal_delta"], add_base + add["one_delta"],
                 neg_base + neg["callee_delta"] + coefficient["reference_delta"]
                 + coefficient["fp_neg"]["modulus_delta"]]
        pools.extend(fp2_base + delta + fp2[name]["modulus_delta"]
                     for delta, name in zip(fp2["callee_deltas"], ("fp_add", "fp_sub", "fp_mul"), strict=True))
        if neg_base % 8 or any(pool % 8 for pool in pools):
            raise ValueError(f"{path}: misaligned G2 callee or field constant")
    if multiply.addition.double.power.data_at(path, os_name, isa, address, 32) != PARAMETER:
        raise ValueError(f"{path}: wrong absolute BLS parameter")
    if isa == "riscv64" and field.elf_executable_bytes(path, entry + len(raw), 2) != SUFFIX:
        raise ValueError(f"{path}: wrong signed multiplication return fetch suffix")
    return (chunks, tuple(off for off, _ in branches),
            tuple(targets[n] - entry for n in ("crypto_bls_g2_mul", negate.G2)), address - entry)


def source(images):
    lines = ["namespace Crypto.BlsG2MulNegXImage", ""]
    for key, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, literal = images[key]
        lines += [f"def {tag}Calls : List Nat := {list(sites)}", f"def {tag}MulDelta : Int := {deltas[0]}", f"def {tag}NegDelta : Int := {deltas[1]}"]
        lines.append(f"def {tag}ParameterDelta : Int := {literal}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{b:02x}" for b in chunk) + "]," for chunk in code)
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsG2MulNegXImage", ""])


def check(build, nm, root, *, generate=False):
    build, root = Path(build), Path(root)
    mul = multiply.check(build, nm, root)
    neg = negate.check(build, nm, root)
    neg.update({k + "-sha": v for k, v in negate.check(build, nm, root, accelerated=True).items()})
    if neg.keys() != mul.keys():
        raise ValueError("unequal multiplication and negation profiles")
    child = {key: {"multiply": mul[key], "negate": neg[key]} for key in mul}
    model = root / MODEL
    def lane(isa):
        images, report = {}, {}
        with TemporaryDirectory(prefix="g2-mul-neg-x-") as tmp:
            for fast in ([False] if isa == "riscv64" else [False, True]):
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    profile = f"{os_name}-{isa}" + ("-sha" if fast else "")
                    folder = build / f"{os_name}-{isa}"
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    probe = Path(tmp) / profile
                    export = ("_" if os_name == "macos" else "") + multiply.addition.EXPORTED
                    common.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    if hashlib.sha256(archive.read_bytes()).hexdigest() != child[profile]["multiply"]["children"]["archive_sha256"]:
                        raise ValueError(f"{profile}: child archive differs")
                    image = inspect(probe, os_name, isa, nm, child[profile])
                    key = isa + ("-adx" if isa == "x86_64" and fast else "")
                    if images.setdefault(key, image) != image:
                        raise ValueError(f"{profile}: scalar image differs")
                    if os_name != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if os_name == "windows" else ""))
                        if inspect(runner, os_name, isa, nm, child[profile]) != image:
                            raise ValueError(f"{profile}: runner scalar differs")
                        if hashlib.sha256(runner.read_bytes()).hexdigest() != child[profile]["multiply"]["children"]["runner_sha256"]:
                            raise ValueError(f"{profile}: child runner differs")
                    report[profile] = {"scalar_sha256": hashlib.sha256(b"".join(image[0])).hexdigest(),
                                       "call_sites": image[1], "callee_deltas": image[2],
                                       "literal_delta": image[3], "children": child[profile],
                                       "return_fetch_suffix": SUFFIX.hex() if isa == "riscv64" else ""}
        return images, report

    images, report = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for models, receipts in pool.map(lane, SIZES):
            images.update(models)
            report.update(receipts)
    if len(report) != 13 or report.keys() != child.keys():
        raise ValueError("unexpected profile count")
    generated = source(images)
    if generate:
        model.write_text(generated)
    if model.read_text() != generated:
        raise ValueError("checked signed multiplication profile image differs")
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--build", type=Path, default=ROOT / "build")
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))

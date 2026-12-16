#!/usr/bin/env python3
"""Check all linked standard G2 cofactor images and their verified G2 children."""
import argparse
import hashlib
import json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_arm64_artifacts as artifacts
import check_bls_g2_mul_neg_x_linked_images as signed
import check_bls_psi_linked_images as psi
import check_bls_psi2_linked_images as psi2
import check_bls_g2_neg_linked_images as negate
import check_bls_fp6_neg_linked_images as common
import check_bls_fp_sub_linked_images as field
from check_bls_fp12_cyclotomic_square_linked_images import calls

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"x86_64": 297, "arm64": 240, "riscv64": 216}
MODEL = "lean/Models/BlsClearCofactorImage.lean"
SUFFIX = bytes.fromhex("1300")
LEAF = "crypto_bls_clear_cofactor"
GROUP_ADD = signed.multiply.addition
GROUP_DOUBLE = GROUP_ADD.double
NAMES = (signed.LEAF, psi.LEAF, GROUP_DOUBLE.LEAF, "crypto_bls_psi2", negate.G2, GROUP_ADD.LEAF)
ORDER = (0, 1, 2, 3, 4, 5, 5, 0, 5, 5, 4, 5)
TAGS = ("Signed", "Psi", "Double", "Psi2", "Neg", "Add")


def inspect(path, os_name, isa, nm, children):
    group = children["signed"]["children"]
    addition = group["multiply"]["children"]
    hashes = (children["signed"]["scalar_sha256"], children["psi"]["code_sha256"],
              addition[GROUP_DOUBLE.LEAF]["code_sha256"], children["psi2"]["code_sha256"],
              group["negate"]["code_sha256"], addition["code_sha256"])
    sizes = (signed.SIZES[isa], psi.SIZES[isa], GROUP_DOUBLE.SIZES[isa], psi2.SIZES[isa],
             negate.LAYOUT[isa][0], GROUP_ADD.SIZES[isa])
    targets = []
    for name, size, digest in zip(NAMES, sizes, hashes, strict=True):
        base, body = common.region(os_name, path, isa, name, size, nm)
        if hashlib.sha256(body).hexdigest() != digest:
            raise ValueError(f"{path}: {name} differs")
        targets.append(base)
    entry, raw = common.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    chunks = field.chunks(path, entry, raw, isa, "llvm-objdump")
    branches = calls(chunks, entry, isa)
    if [dest for _, dest in branches] != [targets[i] for i in ORDER]:
        raise ValueError(f"{path}: wrong cofactor call chain")
    if isa == "riscv64" and field.elf_executable_bytes(path, entry + len(raw), 2) != SUFFIX:
        raise ValueError(f"{path}: wrong cofactor return fetch suffix")
    return chunks, tuple(off for off, _ in branches), tuple(base - entry for base in targets)


def source(images):
    lines = ["namespace Crypto.BlsClearCofactorImage", ""]
    for key, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas = images[key]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(TAGS, deltas, strict=True):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{b:02x}" for b in chunk) + "]," for chunk in code)
        lines.extend(["]", ""])
    return "\n".join(lines + ["end Crypto.BlsClearCofactorImage", ""])


def check(build, nm, root, *, generate=False):
    build, root = Path(build), Path(root)
    sources = {}
    # Child binders select the archive members for their own accelerated profiles.
    for key, module in (("signed", signed), ("psi", psi), ("psi2", psi2)):
        original = artifacts.CORE_OBJECTS
        try:
            sources[key] = module.check(build, nm, root)
        finally:
            artifacts.CORE_OBJECTS = original
    profiles = sources["signed"].keys()
    if any(receipts.keys() != profiles for receipts in sources.values()):
        raise ValueError("unequal cofactor child profiles")
    child = {key: {name: receipts[key] for name, receipts in sources.items()} for key in profiles}
    model = root / MODEL
    def lane(isa):
        images, report = {}, {}
        with TemporaryDirectory(prefix="clear-cofactor-") as tmp:
            for fast in ([False] if isa == "riscv64" else [False, True]):
                for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    profile = f"{os_name}-{isa}" + ("-sha" if fast else "")
                    folder = build / f"{os_name}-{isa}"
                    archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    probe = Path(tmp) / profile
                    export = ("_" if os_name == "macos" else "") + GROUP_ADD.EXPORTED
                    common.relink(isa, os_name, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    if any(hashlib.sha256(archive.read_bytes()).hexdigest() != receipt["archive_sha256"]
                               for receipt in (child[profile]["signed"]["children"]["multiply"]["children"],
                                               child[profile]["psi"], child[profile]["psi2"])):
                        raise ValueError(f"{profile}: child archive differs")
                    image = inspect(probe, os_name, isa, nm, child[profile])
                    key = isa + ("-adx" if isa == "x86_64" and fast else "")
                    if images.setdefault(key, image) != image:
                        raise ValueError(f"{profile}: cofactor image differs")
                    if os_name != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if os_name == "windows" else ""))
                        if inspect(runner, os_name, isa, nm, child[profile]) != image:
                            raise ValueError(f"{profile}: runner cofactor differs")
                        if any(hashlib.sha256(runner.read_bytes()).hexdigest() != receipt["runner_sha256"]
                               for receipt in (child[profile]["signed"]["children"]["multiply"]["children"],
                                               child[profile]["psi"], child[profile]["psi2"])):
                            raise ValueError(f"{profile}: child runner differs")
                    report[profile] = {"code_sha256": hashlib.sha256(b"".join(image[0])).hexdigest(),
                                       "call_sites": image[1], "callee_deltas": image[2],
                                       "children": child[profile],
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
        raise ValueError("checked cofactor profile image differs")
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--build", type=Path, default=ROOT / "build")
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), sort_keys=True))

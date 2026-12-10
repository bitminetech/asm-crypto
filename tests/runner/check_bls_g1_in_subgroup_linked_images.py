#!/usr/bin/env python3
"""Bind all subgroup wrappers, literals and checked direct callees."""
import argparse
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp12_cyclotomic_square_linked_images import calls
import check_bls_fp_add_standard_linked_images as field_add
import check_bls_fp_mul_standard_images as field_mul
import check_bls_g1_mul_standard_profiles as scalar_mul

ROOT = Path(__file__).resolve().parents[2]
MODEL = Path("lean/Models/BlsG1InSubgroupImage.lean")
LEAF = "crypto_bls_g1_in_subgroup"
ENTRY_EXPORT = "crypto_bls_sk_to_pk"
CHILDREN = ("crypto_bls_g1_mul", field_mul.LEAF, field_add.LEAF)
SIZES = {"arm64": 0x214, "riscv64": 0x160, "x86_64": 0x28c}
TAGS = {"arm64": "arm64", "riscv64": "riscv", "x86_64": "x86", "x86_64-adx": "x86ADX"}
BLS_X = 0xD201000000010000
BETA = 0x5F19672FDF76CE51BA69C6076A0F77EADDB3A93BE6F89688DE17D813620A00022E01FFFFFFFEFFFE
LITERALS = (BLS_X.to_bytes(32, "little"), ((BETA << 384) % field_add.P).to_bytes(48, "little"))


def constant_sites(code, isa):
    sites = []
    pc = 0
    signed = field_add.signed
    for i, insn in enumerate(code):
        op = int.from_bytes(insn, "little")
        if isa == "arm64" and op & 0x9f00001f == 0x10000001:
            imm = ((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3)
            sites.append(pc + signed(imm, 21))
        elif isa == "x86_64" and len(insn) == 7 and insn[:3] == b"\x48\x8d\x35":
            sites.append(pc + 7 + struct.unpack_from("<i", insn, 3)[0])
        elif isa == "riscv64" and len(insn) == 4 and op & 0xfff == 0x597:
            addi = int.from_bytes(code[i + 1], "little")
            require(len(code[i + 1]) == 4 and addi & 0xfffff == 0x58593,
                    "subgroup literal AUIPC must be followed by ADDI a1, a1")
            sites.append(pc + 4096 * signed(op >> 12, 20) + signed(addi >> 20, 12))
        pc += len(insn)
    require(len(sites) == 3 and sites[0] == sites[1], "unexpected subgroup literal address setup")
    return sites[0], sites[2]


def inspect(path, os_name, isa, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = field_add.chunks(path, entry, raw, isa, objdump)
    children = [BINDER.symbol(path, nm, leaf=name, elf=os_name == "linux")[0] for name in CHILDREN]
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == children[0:1] * 2 + children[1:2] * 9 + children[2:],
            f"{path}: unexpected subgroup call targets")
    deltas = constant_sites(code, isa)
    for delta, literal, label in zip(deltas, LITERALS, ("scalar", "beta")):
        if os_name == "linux":
            found = field_add.elf_executable_bytes(path, entry + delta, len(literal))
        else:
            reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
            found = reader(path, isa, entry + delta, len(literal), leaf=label)
        require(found == literal, f"{path}: wrong subgroup {label} literal")
    if isa == "riscv64":
        field_add.elf_executable_bytes(path, entry + len(raw), 2)
    return (code, [site for site, _ in branches], [child - entry for child in children], deltas)


def image_source(images):
    namespace = "Crypto.BlsG1InSubgroup.Image"
    lines = [f"namespace {namespace}"]
    for profile, tag in TAGS.items():
        code, sites, child_deltas, literal_deltas = images[profile]
        lines += ["", f"def {tag}Calls : List Nat := {sites}"]
        for label, delta in zip(("MulPoint", "MulField", "AddField", "Scalar", "Beta"),
                                (*child_deltas, *literal_deltas)):
            lines.append(f"def {tag}{label}Delta : Int := {delta}")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{b:02x}" for b in instruction) + "],"
                     for instruction in code)
        lines.append("]")
    return "\n".join(lines + ["", f"end {namespace}", ""])


def check(build, nm, root, *, generate=False):
    children = {
        "g1_mul": scalar_mul.check(build, nm, root),
        "fp_mul": field_mul.check(build, nm, root),
        "fp_add": field_add.check_all_profiles(build, nm, root),
    }
    images, report = {}, {}
    with TemporaryDirectory() as tmp:
        for profile in children["g1_mul"]:
            platform, isa = profile.removesuffix("-sha").split("-")
            fast = profile.endswith("-sha")
            folder = build / f"{platform}-{isa}"
            archive = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
            member = "bls12381x.o" if isa == "x86_64" and fast else "bls12381.o"
            standalone = (folder / member).read_bytes()
            archive_bytes = archive.read_bytes()
            export = ("_" if platform == "macos" else "") + ENTRY_EXPORT
            selected = children["fp_add"][profile]
            require(selected["archive_sha256"] == BINDER.sha256(archive_bytes) and
                    selected["object_sha256"] == BINDER.sha256(standalone),
                    f"{profile}: wrapper and checked field addition use different archive members")
            offset = selected["archive_member_entry"]
            probe = Path(tmp) / profile
            relink(isa, platform, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
            image = inspect(probe, platform, isa, nm, "llvm-objdump")
            model = isa + ("-adx" if isa == "x86_64" and fast else "")
            require(images.setdefault(model, image) == image, f"{profile}: wrapper image differs")
            runner_evidence = {}
            if platform != "macos":
                suffix = ".exe" if platform == "windows" else ""
                runner = folder / (("runner-sha" if fast else "runner") + suffix)
                require(inspect(runner, platform, isa, nm, "llvm-objdump") == image,
                        f"{profile}: runner wrapper image differs")
                runner_evidence["runner_sha256"] = BINDER.sha256(runner.read_bytes())
            code, sites, callee_deltas, literal_deltas = image
            report[profile] = {
                "wrapper_sha256": BINDER.sha256(b"".join(code)),
                "call_sites": sites,
                "callee_deltas": callee_deltas,
                "literal_deltas": literal_deltas,
                "archive_sha256": BINDER.sha256(archive_bytes),
                "object_sha256": BINDER.sha256(standalone),
                "archive_member_offset": offset,
                "relink_sha256": BINDER.sha256(probe.read_bytes()),
                "children": {name: profiles[profile] for name, profiles in children.items()},
                **runner_evidence,
            }
    require(len(report) == 13 and all(report.keys() == profiles.keys() for profiles in children.values()),
            "unexpected subgroup build profile coverage")
    model_file = root / MODEL
    expected = image_source(images)
    if generate:
        model_file.write_text(expected)
    else:
        require(model_file.read_text() == expected, "subgroup profile differs from checked Lean images")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

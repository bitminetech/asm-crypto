"""Bind the local KZG Cell Challenge and its exact callee targets on all seven builds."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/runner"))
from check_arm64_artifacts import archive_object, model_image as arm_sha_model, require
from check_kzg_fr_mul_linked_images import elf_executable_bytes, relocs_at, signed
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at


import check_kzg_fr_from_digest_linked_images as digest
from check_riscv64_sha256_artifacts import model_image as rv_sha_model, symbol_image
from check_x86_sha256_artifacts import image_source as x86_sha_source


WRAPPER = "crypto_kzg_cell_challenge"
PUBLIC = "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge"
SHA = "crypto_sha256"
FR = "crypto_kzg_fr_from_digest"
TARGETS = {
    "arm64": (348, ("linux", "windows", "macos")),
    "x86_64": (299, ("linux", "windows", "macos")),
    "riscv64": (576, ("linux",)),
}


def nm(path):
    rows = subprocess.check_output(["llvm-nm", "-n", path], text=True).splitlines()
    match = (re.fullmatch(r"([0-9a-fA-F]+) ([tT]) _?(crypto_\w+)", r) for r in rows)
    return {m[3]: (int(m[1], 16), m[2]) for m in match if m}


def relink(output, archive, isa, os_name):
    if os_name == "linux":
        command = ["ld.lld", f"--entry={PUBLIC}", "-Ttext=0x220000", "-o", output, archive]
    elif os_name == "windows":
        machine = "arm64" if isa == "arm64" else "x64"
        command = ["lld-link", f"/machine:{machine}", f"/entry:{PUBLIC}",
                   "/subsystem:console", "/nodefaultlib", "/timestamp:0",
                   "/debug:dwarf", f"/out:{output}", archive]
    else:
        command = ["ld64.lld", "-arch", isa, "-platform_version", "macos", "12.0", "12.0",
                   "-no_uuid", "-e", "_" + PUBLIC, "-u", "_" + PUBLIC, "-o", output, archive]
    subprocess.run(command, check=True)


def disassemble(exe, address, width):
    return subprocess.check_output(["llvm-objdump", "-d", f"--start-address={address}",
                                    f"--stop-address={address + width}", exe], text=True)


def executable_bytes(exe, os_name, isa, address, width):
    if os_name == "linux":
        return elf_executable_bytes(exe, address, width)
    if os_name == "windows":
        return pe_code_at(exe, isa, address, width, leaf=WRAPPER)
    return macho_code_at(exe, isa, address, width, leaf=WRAPPER)


def edges(code, address, isa):
    def word(off):
        return int.from_bytes(code[off:off + 4], "little")

    if isa == "arm64":
        def bl(off):
            op = word(off)
            require(op >> 26 == 0x25, "expected direct BL")
            return address + off + 4 * signed(op & 0x3ffffff, 26)

        op = word(84)
        require(op & 0x9f00001f == 0x10000009, "expected ADR to x9")
        domain = address + 84 + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)
        return bl(304), bl(316), domain

    if isa == "x86_64":
        def call(off):
            require(code[off] == 0xe8, "expected direct CALL rel32")
            return address + off + 5 + signed(word(off + 1), 32)

        def rip_load(off):
            require(code[off:off + 3] == bytes.fromhex("488b05"), "expected RIP-relative MOV into RAX")
            return address + off + 7 + signed(word(off + 3), 32)

        domain = rip_load(69)
        require(rip_load(81) == domain + 8, "domain loads are not consecutive")
        return call(268), call(279), domain

    def jal(off):
        op = word(off)
        require(op & 0xfff == 0xef, "expected relaxed JAL to ra")
        immediate = (op >> 31) * (1 << 20) + ((op >> 21) & 0x3ff) * 2
        immediate += ((op >> 20) & 1) * (1 << 11) + (op & 0xff000)
        return address + off + signed(immediate, 21)

    up, immediate = word(84), word(88)
    require(up & 0xfff == 0x317 and immediate & 0xfffff == 0x30313, "expected AUIPC/ADDI to t1")
    domain = address + 84 + (signed(up >> 12, 20) << 12) + signed(immediate >> 20, 12)
    return jal(534), jal(542), domain


def inventory(root, output, name, exe, isa, os_name, width, digest_models, fr_models):
    symbols = nm(exe)
    address, visibility = symbols[WRAPPER]
    require(visibility == "t", f"{name}: challenge entry is not local")
    code = executable_bytes(exe, os_name, isa, address, width)
    sha, fr, pool = edges(code, address, isa)
    require(sha == symbols[SHA][0] and fr == symbols[FR][0], f"{name}: linked call target differs")
    require(executable_bytes(exe, os_name, isa, pool, 16) == b"RCKZGCBATCH__V1_", f"{name}: domain differs")

    fr_entry, fr_code, fr_delta = digest.check_linked(exe, os_name, isa, "llvm-nm")
    operations, delta, literal = digest_models[isa]
    require(fr_entry == fr and fr_code == b"".join(operations) and fr_delta == delta,
            f"{name}: linked Fr-from-digest differs from the checked image")
    require(digest.r2_bytes(exe, os_name, isa, fr + literal) == digest.R2, f"{name}: wrong R2")
    digest.check_callee(exe, os_name, isa, fr + delta, fr_models[isa])

    if isa == "riscv64":
        require(symbol_image(exe, "llvm-nm") == rv_sha_model(root), f"{name}: RV64 SHA image differs")
    elif isa == "arm64":
        expected = arm_sha_model(root)
        require(executable_bytes(exe, os_name, isa, sha, len(expected)) == expected,
                f"{name}: ARM64 SHA image differs")
    else:
        actual = executable_bytes(exe, os_name, isa, sha, 1200)
        require(x86_sha_source(actual) == (root / "lean/Models/X86SHA256Image.lean").read_text(),
                f"{name}: x86 SHA image differs")

    (output / f"{name}.objdump").write_text(disassemble(exe, address, width))
    return {"entry": address, "code": code.hex(), "sha_target_delta": sha - address,
            "fr_target_delta": fr - address, "domain_delta": pool - address,
            "executable_sha256": hashlib.sha256(exe.read_bytes()).hexdigest()}


def object_provenance(obj, os_name, isa, address, raw_code, linked):
    section = "__text" if os_name == "macos" else ".text"
    rows = relocs_at(obj, address, len(raw_code), section, "llvm-objdump")
    compare = bytearray(linked)
    if isa == "riscv64":
        expected = [
            (84, "R_RISCV_PCREL_HI20"), (84, "R_RISCV_RELAX"),
            (88, "R_RISCV_PCREL_LO12_I"), (88, "R_RISCV_RELAX"),
            (260, "R_RISCV_BRANCH"), (300, "R_RISCV_RVC_JUMP"),
            (304, "R_RISCV_BRANCH"), (528, "R_RISCV_RVC_JUMP"),
            (534, "R_RISCV_CALL_PLT"), (534, "R_RISCV_RELAX"),
            (546, "R_RISCV_CALL_PLT"), (546, "R_RISCV_RELAX"),
        ]
        require([(off, kind) for off, kind, _ in rows] == expected, f"{obj}: relocation layout differs")
        require(rows[8][2] == SHA and rows[10][2] == FR, f"{obj}: object call targets differ")
        require(all(rows[i][2] == "*ABS*" for i in (1, 3, 9, 11)), f"{obj}: unexpected relaxation addend")
        require(raw_code[84:92] == bytes.fromhex("1703000013030300"), f"{obj}: pool placeholder differs")
        require(raw_code[534:542] == raw_code[546:554] == bytes.fromhex("97000000e7800000"),
                f"{obj}: call placeholder differs")
        for off, width in [(84, 8), (260, 4), (300, 2), (304, 4), (528, 2)]:
            compare[off:off+width] = raw_code[off:off+width]
        compare[542:546] = raw_code[546:554]
        compare[534:538] = raw_code[534:542]
    else:
        spec = {
            ("linux", "arm64"): [(304, "R_AARCH64_CALL26", SHA)],
            ("windows", "arm64"): [(304, "IMAGE_REL_ARM64_BRANCH26", SHA),
                                   (316, "IMAGE_REL_ARM64_BRANCH26", FR)],
            ("macos", "arm64"): [(304, "ARM64_RELOC_BRANCH26", "_" + SHA)],
            ("linux", "x86_64"): [(269, "R_X86_64_PLT32", SHA + "-0x4")],
            ("windows", "x86_64"): [(269, "IMAGE_REL_AMD64_REL32", SHA),
                                    (280, "IMAGE_REL_AMD64_REL32", FR)],
            ("macos", "x86_64"): [(72, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"),
                                  (84, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"),
                                  (269, "X86_64_RELOC_BRANCH", "_" + SHA),
                                  (280, "X86_64_RELOC_BRANCH", FR)],
        }
        require(sorted(rows) == spec[(os_name, isa)], f"{obj}: object relocations differ")
        for off, _, _ in rows:
            compare[off:off + 4] = raw_code[off:off + 4]
    require(compare == raw_code, f"{obj}: linked entry differs outside allowed relocations")
    return rows

def verify(root, build, output):
    output.mkdir(parents=True, exist_ok=True)
    receipts, digest_models, fr_models = digest.verify(
        build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / digest.IMAGE).read_text() == digest.image_source(digest_models),
            "Fr-from-digest fixture differs")
    require((root / digest.fr.IMAGE).read_text() == digest.fr.image_source(fr_models),
            "Fr-multiply fixture differs")
    reports = {}
    with TemporaryDirectory() as tmp:
        for isa, (width, systems) in TARGETS.items():
            for os_name in systems:
                target = f"{os_name}-{isa}"
                folder = build / target
                archive = folder / "libasm-crypto.a"
                library = archive.read_bytes()
                symbol = lambda name: ("_" + name if os_name == "macos" else name).encode()
                for member, function in (("bls12381.o", PUBLIC), ("sha256.o", SHA)):
                    raw = (folder / member).read_bytes()
                    require(archive_object(library, member) == raw, f"{target}: member {member}")
                    archive_binding(os_name, library, raw, symbol(function), member)

                obj = folder / "bls12381.o"
                at = nm(obj)[WRAPPER][0]
                obj_width = width + (8 if isa == "riscv64" else 0)
                section = "__text" if os_name == "macos" else ".text"
                raw_wrapper = bytes(object_text("llvm-objdump", obj, section))[at:at + obj_width]
                probe = Path(tmp) / target
                relink(probe, archive, isa, os_name)
                reports[target] = {
                    "object_code": raw_wrapper.hex(),
                    "probe": inventory(root, output, target, probe, isa, os_name, width, digest_models, fr_models),
                    "archive_sha256": hashlib.sha256(library).hexdigest(),
                    "fr_provenance": receipts[target],
                }
                if os_name != "macos":
                    runner = folder / ("runner.exe" if os_name == "windows" else "runner")
                    reports[target]["runner"] = inventory(
                        root, output, target + "-runner", runner, isa, os_name, width, digest_models, fr_models)
                reports[target]["object_relocations"] = object_provenance(
                    obj, os_name, isa, at, raw_wrapper, bytes.fromhex(reports[target]["probe"]["code"]))
    return reports


def image_source(inventory):
    isa_names = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}
    sha_sites = {"arm64": (304, 4), "x86_64": (268, 5), "riscv64": (534, 4)}
    lines = [
        "namespace Crypto.Kzg.CellChallenge",
        "",
        "/-- Exact linked entry bytes and linked callee offsets, measured from wrapper entry. -/",
        "structure LinkedImage where",
        "  code : ByteArray",
        "  shaOffset : Int",
        "  digestOffset : Int",
        "",
    ]
    for isa, ns in isa_names.items():
        lines.extend((f"namespace {ns}", ""))
        for target, row in inventory.items():
            if not target.endswith(isa):
                continue
            target_name = target.split('-', 1)[0]
            for source in ('probe', 'runner'):
                if source not in row:
                    continue
                image = row[source]
                image_name = target_name + source.title()
                code = bytes.fromhex(image['code'])
                lines.append(f"def {image_name} : LinkedImage where")
                lines.append("  code := ⟨#[")
                for i in range(0, len(code), 12):
                    literal = ", ".join(f"0x{b:02x}" for b in code[i:i + 12])
                    lines.append(f"    {literal}" + ("," if i + 12 < len(code) else "]⟩"))
                lines.append(f"  shaOffset := {image['sha_target_delta']}")
                lines.append(f"  digestOffset := {image['fr_target_delta']}")
                lines.append("")
        lo, width = sha_sites[isa]
        lines.extend((f"def shaCallOffset : Nat := {lo}", f"def shaCallWidth : Nat := {width}", "",
                      f"end {ns}", ""))
    lines.extend(("end Crypto.Kzg.CellChallenge", ""))
    return "\n".join(lines)

IMAGE = "lean/Models/KzgCellChallengeImage.lean"

def check(build, nm, checkout):
    require(nm == "llvm-nm", "cell challenge relink requires LLVM tools")
    with TemporaryDirectory() as tmp:
        reports = verify(checkout, build, Path(tmp))
    require((checkout / IMAGE).read_text() == image_source(reports), "linked KZG cell challenge image differs")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    options = parser.parse_args()
    print(json.dumps(check(options.build, "llvm-nm", ROOT), indent=2, sort_keys=True))

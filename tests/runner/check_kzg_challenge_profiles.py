#!/usr/bin/env python3
"""Verify the exact KZG challenge images and their same-profile callees."""

import argparse
from hashlib import sha256
import json
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_kzg_fr_mul_linked_images import elf_executable_bytes, relocs_at, signed
from check_x25519_add_linked_images import archive_binding, macho_code_at, object_text, pe_code_at
import check_kzg_fr_from_digest_linked_images as fr
import check_sha256_linked_images as sha
from check_arm64_artifacts import require
from check_hmac_key_linked_images import call_target

ROOT = Path(__file__).resolve().parents[2]
PROFILE = "lean/Models/KzgChallengeProfiles.lean"
SITES = {
    "arm64": (232, 176, 192, 92, 0),
    "x86_64": (184, 142, 157, 64, 0),
    "riscv64": (238, 182, 200, 84, 2),
}


WRAPPER = "crypto_kzg_challenge"
PUBLIC = "crypto_kzg_compute_challenge"
SHA = "crypto_sha256"
FR = "crypto_kzg_fr_from_digest"
SYSTEMS = {
    "arm64": ("linux", "windows", "macos"),
    "x86_64": ("linux", "windows", "macos"),
    "riscv64": ("linux",),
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


def executable_bytes(exe, os_name, isa, address, width):
    if os_name == "linux":
        return elf_executable_bytes(exe, address, width)
    if os_name == "windows":
        return pe_code_at(exe, isa, address, width, leaf=WRAPPER)
    return macho_code_at(exe, isa, address, width, leaf=WRAPPER)


def domain_address(isa, code, entry, site):
    def word(offset):
        return int.from_bytes(code[offset:offset + 4], "little")

    if isa == "arm64":
        op = word(site)
        require(op & 0x9f00001f == 0x10000009, "challenge domain ADR differs")
        return entry + site + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)
    if isa == "x86_64":
        for offset in (site, site + 11):
            require(code[offset:offset + 3] == bytes.fromhex("488b05"),
                    "challenge domain load differs")
        first = entry + site + 7 + signed(word(site + 3), 32)
        second = entry + site + 18 + signed(word(site + 14), 32)
        require(second == first + 8, "challenge domain loads are not consecutive")
        return first
    up, down = word(site), word(site + 4)
    require(up & 0xfff == 0x317 and down & 0xfffff == 0x30313,
            "challenge domain AUIPC/ADDI differs")
    return entry + site + (signed(up >> 12, 20) << 12) + signed(down >> 20, 12)


def capture(directory, binary, system, isa, variant, root, fr_models):
    size, sha_site, fr_site, domain_site, suffix = SITES[isa]
    symbols = nm(binary)
    entry, visibility = symbols[WRAPPER]
    require(visibility == "t" and entry % 16 == 0, "challenge entry linkage or alignment differs")
    actual = executable_bytes(binary, system, isa, entry, size + suffix)
    hash_address = symbols[SHA][0]
    fr_address = symbols[FR][0]
    require(call_target(isa, actual, sha_site, entry) == hash_address, "challenge SHA call target differs")
    require(call_target(isa, actual, fr_site, entry) == fr_address, "challenge Fr call target differs")
    domain = domain_address(isa, actual, entry, domain_site)
    require(executable_bytes(binary, system, isa, domain, 16) == b"FSBLOBVERIFY_V1_",
            "challenge domain bytes differ")
    sha_record = sha.check_target(directory, binary, system, isa, variant, root, "llvm-nm")
    digest_entry, digest_code, mul_delta = fr.check_linked(binary, system, isa, "llvm-nm")
    require(digest_entry == fr_address, "challenge Fr entry differs")
    r2 = fr.r2_target(digest_code, fr_address, isa)
    require(fr.r2_bytes(binary, system, isa, r2) == fr.R2, "challenge Fr R2 differs")
    fr.check_callee(binary, system, isa, fr_address + mul_delta, fr_models[isa])
    return {
        "entry": entry,
        "code": actual[:size].hex(),
        "fetch_suffix": actual[size:].hex(),
        "domain_delta": domain - entry,
        "sha_delta": hash_address - entry,
        "digest_delta": fr_address - entry,
        "digest_code": digest_code.hex(),
        "multiply_delta": mul_delta,
        "r2_delta": r2 - fr_address,
        "sha": sha_record,
        "executable_sha256": sha256(binary.read_bytes()).hexdigest(),
    }


def object_provenance(path, system, isa, linked):
    size, sha_site, fr_site, domain_site, _ = SITES[isa]
    address, visibility = nm(path)[WRAPPER]
    require(visibility == "t", "object challenge entry is not local")
    section = "__text" if system == "macos" else ".text"
    extent = size + (8 if isa == "riscv64" else 0)
    raw = bytes(object_text("llvm-objdump", path, section))[address:address + extent]
    rows = relocs_at(path, address, extent, section, "llvm-objdump")
    compare = bytearray.fromhex(linked)
    if isa == "riscv64":
        expected = [
            (40, "R_RISCV_BRANCH"),
            (domain_site, "R_RISCV_PCREL_HI20"), (domain_site, "R_RISCV_RELAX"),
            (domain_site + 4, "R_RISCV_PCREL_LO12_I"), (domain_site + 4, "R_RISCV_RELAX"),
            (sha_site, "R_RISCV_CALL_PLT"), (sha_site, "R_RISCV_RELAX"),
            (fr_site + 4, "R_RISCV_CALL_PLT"), (fr_site + 4, "R_RISCV_RELAX"),
            (fr_site + 12, "R_RISCV_RVC_JUMP"),
        ]
        require([(off, kind) for off, kind, _ in rows] == expected,
                "challenge RV64 relocation layout differs")
        require(rows[5][2] == SHA and rows[7][2] == FR,
                "challenge RV64 object call target differs")
        require(all(rows[i][2] == "*ABS*" for i in (2, 4, 6, 8)),
                "challenge RV64 relaxation operand differs")
        require(raw[domain_site:domain_site + 8] == bytes.fromhex("1703000013030300"),
                "challenge RV64 domain placeholder differs")
        require(raw[sha_site:sha_site + 8] == raw[fr_site + 4:fr_site + 12] ==
                bytes.fromhex("97000000e7800000"), "challenge RV64 call placeholder differs")
        compare[fr_site:fr_site + 4] = raw[fr_site + 4:fr_site + 12]
        compare[sha_site:sha_site + 4] = raw[sha_site:sha_site + 8]
        for offset, length in ((40, 4), (domain_site, 8), (fr_site + 12, 2)):
            compare[offset:offset + length] = raw[offset:offset + length]
    else:
        expected = {
            ("linux", "arm64"): [(sha_site, "R_AARCH64_CALL26", SHA)],
            ("windows", "arm64"): [(sha_site, "IMAGE_REL_ARM64_BRANCH26", SHA),
                                   (fr_site, "IMAGE_REL_ARM64_BRANCH26", FR)],
            ("macos", "arm64"): [(sha_site, "ARM64_RELOC_BRANCH26", "_" + SHA)],
            ("linux", "x86_64"): [(sha_site + 1, "R_X86_64_PLT32", SHA + "-0x4")],
            ("windows", "x86_64"): [(sha_site + 1, "IMAGE_REL_AMD64_REL32", SHA),
                                    (fr_site + 1, "IMAGE_REL_AMD64_REL32", FR)],
            ("macos", "x86_64"): [
                (domain_site + 3, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"),
                (domain_site + 14, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"),
                (sha_site + 1, "X86_64_RELOC_BRANCH", "_" + SHA),
                (fr_site + 1, "X86_64_RELOC_BRANCH", FR),
            ],
        }
        require(sorted(rows) == expected[system, isa], "challenge object relocations differ")
        for offset, _, _ in rows:
            compare[offset:offset + 4] = raw[offset:offset + 4]
    require(compare == raw, "challenge object code differs outside the checked relocations")
    return {"code_sha256": sha256(raw).hexdigest(), "relocations": rows}


def collect(build, root, *, mutations=False):
    children, digests, fr_models = fr.verify(build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
    require((root / fr.IMAGE).read_text() == fr.image_source(digests),
            "Fr-from-digest fixture differs")
    require((root / fr.fr.IMAGE).read_text() == fr.fr.image_source(fr_models),
            "Fr multiply fixture differs")
    records = {}
    with TemporaryDirectory(prefix="challenge-images-") as temporary:
        for isa, systems in SYSTEMS.items():
            for system in systems:
                directory = build / f"{system}-{isa}"
                for variant in (("",) if isa == "riscv64" else ("", "-sha")):
                    profile = f"{system}-{isa}{variant}"
                    archive = directory / f"libasm-crypto{variant}.a"
                    library = archive.read_bytes()
                    member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
                    obj = (directory / member).read_bytes()
                    symbol = ("_" if system == "macos" else "") + PUBLIC
                    binding = archive_binding(system, library, obj, symbol.encode(), member)
                    linked = Path(temporary) / profile
                    relink(linked, archive, isa, system)
                    record = {"archive_sha256": sha256(library).hexdigest(),
                              "object_sha256": sha256(obj).hexdigest(),
                              "probe": capture(directory, linked, system, isa, variant, root, fr_models)}
                    record["object_code"] = object_provenance(
                        directory / member, system, isa, record["probe"]["code"])
                    if system != "macos":
                        ext = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{ext}"
                        record["runner"] = capture(directory, runner, system, isa, variant, root, fr_models)
                    child = children[profile]
                    require(child["archive_sha256"] == record["archive_sha256"] and
                            child["object_sha256"] == record["object_sha256"],
                            f"{profile}: digest and challenge archive member differ")
                    record["archive_member_entry"] = binding
                    record["digest_receipt"] = child
                    instructions, mul_delta, radix_delta = digests[isa]
                    for label in ("probe", "runner") if system != "macos" else ("probe",):
                        image = record[label]
                        require(image["digest_code"] == b"".join(instructions).hex() and
                                (image["multiply_delta"], image["r2_delta"]) == (mul_delta, radix_delta),
                                f"{profile} {label}: digest implementation or placement differs")
                    if mutations:
                        mutate(directory, linked, system, isa, variant, root, fr_models, record["probe"])
                    records[profile] = record
    return records


def checked_capture(directory, binary, system, isa, variant, root, fr_models, expected):
    record = capture(directory, binary, system, isa, variant, root, fr_models)
    require(record["code"] == expected["code"], "challenge instructions differ")
    require(record["fetch_suffix"] == expected["fetch_suffix"], "challenge RV64 fetch suffix differs")


def mutate(directory, binary, system, isa, variant, root, fr_models, record):
    original = binary.read_bytes()
    body = bytes.fromhex(record["code"] + record["fetch_suffix"])
    sha_image, _, constants = sha.expected_model(isa, variant, root)
    size, sha_site, fr_site, _, suffix = SITES[isa]
    relocation_byte = 1 if isa == "x86_64" else 2
    tests = [
        (body, 0, "challenge instructions differ"),
        (body, sha_site + relocation_byte, "challenge SHA call target differs"),
        (body, fr_site + relocation_byte, "challenge Fr call target differs"),
        (sha_image, constants, "SHA-256 instructions or constants differ from Lean"),
        (b"FSBLOBVERIFY_V1_", 0, "challenge domain bytes differ"),
    ]
    if suffix:
        tests.append((body, size, "challenge RV64 fetch suffix differs"))
    for tag, (needle, offset, rejection) in enumerate(tests):
        position = original.find(needle)
        require(position >= 0 and original.find(needle, position + 1) < 0,
                "mutation bytes do not uniquely identify the linked region")
        poisoned = binary.with_name(binary.name + f".mutation-{tag}")
        index = position + offset
        poisoned.write_bytes(original[:index] + bytes([original[index] ^ 1]) + original[index + 1:])
        try:
            checked_capture(directory, poisoned, system, isa, variant, root, fr_models, record)
        except ValueError as error:
            require(str(error).endswith(rejection), f"challenge mutation failed at another gate: {error}")
        else:
            raise ValueError(f"challenge linked mutation was accepted: {rejection}")


def model(records):
    def byte_array(value):
        raw = bytes.fromhex(value)
        lines = [", ".join(f"0x{byte:02x}" for byte in raw[i:i + 12]) for i in range(0, len(raw), 12)]
        return "#[\n    " + ",\n    ".join(lines) + "]" if lines else "#[]"

    result = [
        "namespace Crypto.Kzg.Challenge.Profiles",
        "",
        "structure Linked where",
        "  entry : Nat",
        "  instructions : Array UInt8",
        "  fetchSuffix : Array UInt8",
        "  digestInstructions : Array UInt8",
        "  shaDelta : Int",
        "  digestDelta : Int",
        "  multiplyDelta : Int",
        "  domainDelta : Int",
        "  radixDelta : Int",
        "",
    ]
    for profile, record in sorted(records.items()):
        for binding in ("probe", "runner"):
            if binding not in record:
                continue
            image = record[binding]
            name = profile.replace("-", "_") + "_" + binding
            result.extend([
                f"def {name} : Linked where",
                f"  entry := {image['entry']}",
                f"  instructions := {byte_array(image['code'])}",
                f"  fetchSuffix := {byte_array(image['fetch_suffix'])}",
                f"  digestInstructions := {byte_array(image['digest_code'])}",
                f"  shaDelta := {image['sha_delta']}",
                f"  digestDelta := {image['digest_delta']}",
                f"  multiplyDelta := {image['multiply_delta']}",
                f"  domainDelta := {image['domain_delta']}",
                f"  radixDelta := {image['r2_delta']}",
                "",
            ])
    return "\n".join(result + ["end Crypto.Kzg.Challenge.Profiles", ""])


def check(build, root=ROOT, *, mutations=False):
    records = collect(build, root, mutations=mutations)
    require((root / PROFILE).read_text() == model(records), "challenge linked profile model differs")
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    if options.derive_image:
        records = collect(options.build, ROOT)
        options.derive_image.write_text(model(records))
    else:
        records = check(options.build, mutations=options.mutations)
    print(json.dumps(records, indent=2, sort_keys=True))

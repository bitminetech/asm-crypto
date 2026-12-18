"""Bind both XMD entries and the selected SHA-256 body to all linked profiles."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_fp_pow_linked_images import RV_ABSOLUTE_CALL, local_symbols
from check_hmac_key_linked_images import call_target
from check_kzg_challenge_profiles import SYSTEMS, nm, executable_bytes
from check_kzg_fr_inverse_linked_images import rv_local_target
from check_kzg_fr_mul_linked_images import relocs_at, signed
from check_x25519_add_linked_images import archive_binding, object_text
import check_sha256_linked_images as sha

ROOT = Path(__file__).resolve().parents[2]
PROFILE = "lean/Models/BlsXmdProfiles.lean"
PUBLIC = "crypto_bls_expand_message_xmd"
WRAPPER = "crypto_bls_xmd"
SHA = "crypto_sha256"
DOMAIN = b"H2C-OVERSIZE-DST-"
# Worker width, three SHA calls, prefix address, public width, worker call and fetch suffix size.
SITES = {
    "arm64": (596, (152, 332, 432), 76, 192, 96, 0),
    "x86_64": (612, (123, 313, 471), 67, 118, 58, 0),
    "riscv64": (604, (164, 346, 450), 74, 180, 82, 2),
}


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


def domain_address(isa, body, entry, site):
    def word(i):
        return int.from_bytes(body[i:i + 4], "little")

    pc = entry + site
    if isa == "arm64":
        op = word(site)
        require(op & 0x9F00001F == 0x10000009, "XMD prefix ADR differs")
        return pc + signed(((op >> 5) & 0x7ffff) * 4 + ((op >> 29) & 3), 21)
    if isa == "x86_64":
        require(body[site:site + 3] == bytes.fromhex("488d35"), "XMD prefix LEA differs")
        return pc + 7 + signed(word(site + 3), 32)
    up, down = word(site), word(site + 4)
    require(up & 0xfff == 0x297 and down & 0xfffff == 0x28293, "XMD prefix AUIPC/ADDI differs")
    return pc + (signed(up >> 12, 20) << 12) + signed(down >> 20, 12)


def capture(directory, binary, system, isa, variant, root):
    width, sites, literal, outer, call, extra = SITES[isa]
    symbols = nm(binary)
    entry, local = symbols[WRAPPER]
    checked, exported = symbols[PUBLIC]
    require(local == "t" and exported == "T" and entry % 16 == checked % 16 == 0,
            "XMD entry linkage or alignment differs")
    body = executable_bytes(binary, system, isa, entry, width + extra)
    public = executable_bytes(binary, system, isa, checked, outer + extra)
    require(call_target(isa, public, call, checked) == entry, "XMD worker call target differs")
    digest = symbols[SHA][0]
    for site in sites:
        require(call_target(isa, body, site, entry) == digest, "XMD SHA call target differs")
    domain = domain_address(isa, body, entry, literal)
    require(domain % 8 == 0 and executable_bytes(binary, system, isa, domain, len(DOMAIN)) == DOMAIN,
            "XMD domain bytes differ")
    child = sha.check_target(directory, binary, system, isa, variant, root, "llvm-nm")
    require(child["routines"][SHA]["entry_address"] == digest, "XMD SHA address differs")
    return {
        "entry": entry, "code": body[:width].hex(), "fetch_suffix": body[width:].hex(),
        "public_entry": checked, "public_code": public[:outer].hex(), "public_suffix": public[outer:].hex(),
        "domain_delta": domain - entry, "sha_delta": digest - entry,
        "sha": child, "executable_sha256": sha256(binary.read_bytes()).hexdigest(),
    }


def verify_riscv(obj, name, raw, linked, start, sites, target, rows, text):
    symbols = local_symbols(obj, "llvm-nm")
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    branches = (70, 112, 184, 252, 300, 406, 474, 490, 512) if name == WRAPPER else (36, 50, 58, 66, 78)
    jumps = (176, 582) if name == WRAPPER else ()
    expected = [(off, "R_RISCV_BRANCH") for off in branches] + [(off, "R_RISCV_RVC_JUMP") for off in jumps]
    targets = {(offset, kind): symbol for offset, kind, symbol in rows}
    patched = bytearray(linked)

    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    for offset, kind in expected:
        site = relaxed(offset)
        dest, width, mask = rv_local_target(linked, site, kind)
        require(0 <= dest < len(linked) and dest == relaxed(symbols[targets[offset, kind]] - start),
                "XMD branch target differs")
        op = int.from_bytes(linked[site:site + width], "little")
        patched[site:site + width] = (op & ~mask).to_bytes(width, "little")
    if name == WRAPPER:
        literal = SITES["riscv64"][2]
        expected.extend(((literal, "R_RISCV_PCREL_HI20"), (literal, "R_RISCV_RELAX"),
                         (literal + 4, "R_RISCV_PCREL_LO12_I"), (literal + 4, "R_RISCV_RELAX")))
        base = symbols[targets[literal, "R_RISCV_PCREL_HI20"]]
        require(symbols[targets[literal + 4, "R_RISCV_PCREL_LO12_I"]] == start + literal and
                text[base:base + len(DOMAIN)] == DOMAIN, "XMD prefix relocation differs")
        patched[literal:literal + 8] = bytes.fromhex("9702000093820200")
    for source, site in reversed(list(zip(source_sites, sites, strict=True))):
        expected.extend(((source, "R_RISCV_CALL_PLT"), (source, "R_RISCV_RELAX")))
        require(targets[source, "R_RISCV_CALL_PLT"] == target, "XMD object call differs")
        patched[site:site + 4] = RV_ABSOLUTE_CALL
    require(sorted(targets) == sorted(expected) and len(targets) == len(rows) and
            all(sym == "*ABS*" for _, kind, sym in rows if kind == "R_RISCV_RELAX"),
            "unexpected XMD relocations")
    require(patched == raw, "XMD object differs outside RISC-V relocations")


def provenance(obj, system, isa, image):
    _, sites, literal, _, call, _ = SITES[isa]
    symbols = nm(obj)
    section = "__text" if system == "macos" else ".text"
    text = bytes(object_text("llvm-objdump", obj, section))
    receipt = {}
    for name, key, offsets, target in ((PUBLIC, "public_code", (call,), WRAPPER), (WRAPPER, "code", sites, SHA)):
        start, kind = symbols[name]
        require(kind == ("T" if name == PUBLIC else "t"), "XMD object visibility differs")
        linked = bytes.fromhex(image[key])
        length = len(linked) + (4 * len(offsets) if isa == "riscv64" else 0)
        raw = text[start:start + length]
        rows = relocs_at(obj, start, length, section, "llvm-objdump")
        receipt[name] = {"code_sha256": sha256(raw).hexdigest(), "relocations": rows}
        if isa == "riscv64":
            verify_riscv(obj, name, raw, linked, start, offsets, target, rows, text)
            continue
        expected = []
        patched = bytearray(linked)
        if target == SHA or system == "windows" or (system, isa) == ("macos", "x86_64"):
            reloc = {
                ("linux", "arm64"): "R_AARCH64_CALL26", ("linux", "x86_64"): "R_X86_64_PLT32",
                ("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26", ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "arm64"): "ARM64_RELOC_BRANCH26", ("macos", "x86_64"): "X86_64_RELOC_BRANCH",
            }[system, isa]
            symbol = "_" + target if system == "macos" and target == SHA else target
            if (system, isa) == ("linux", "x86_64"):
                symbol += "-0x4"
            for site in offsets:
                pos = site + int(isa == "x86_64")
                expected.append((pos, reloc, symbol))
                patched[pos:pos + 4] = bytes.fromhex("00000094") if isa == "arm64" else bytes(4)
        if name == WRAPPER:
            if (system, isa) == ("macos", "x86_64"):
                symbol = "crypto_kzg_recover_cells_and_kzg_proofs"
                pos = literal + 3
                expected.append((pos, "X86_64_RELOC_SIGNED", "_" + symbol))
                base = symbols[symbol][0] + int.from_bytes(raw[pos:pos + 4], "little", signed=True)
                patched[pos:pos + 4] = raw[pos:pos + 4]
            else:
                base = domain_address(isa, raw, start, literal)
            require(text[base:base + len(DOMAIN)] == DOMAIN, "object XMD domain differs")
        require(sorted(rows) == sorted(expected) and patched == raw, "XMD object instructions or relocations differ")
    return receipt


def collect(build, root, *, mutations=False):
    def inspect_isa(isa):
        records = {}
        with TemporaryDirectory(prefix="xmd-images-") as temporary:
            for system in SYSTEMS[isa]:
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
                              "probe": capture(directory, linked, system, isa, variant, root)}
                    record["object_code"] = provenance(
                        directory / member, system, isa, record["probe"])
                    if system != "macos":
                        ext = ".exe" if system == "windows" else ""
                        runner = directory / f"runner{variant}{ext}"
                        record["runner"] = capture(directory, runner, system, isa, variant, root)
                    record["archive_member_entry"] = binding
                    if mutations:
                        mutate(directory, linked, system, isa, variant, root, record["probe"])
                    records[profile] = record
        return records

    with ThreadPoolExecutor(max_workers=3) as pool:
        records = {key: value for group in pool.map(inspect_isa, SYSTEMS) for key, value in group.items()}
    require(len(records) == 13, "missing XMD profile")
    return records


def checked_capture(directory, binary, system, isa, variant, root, expected):
    record = capture(directory, binary, system, isa, variant, root)
    for key in ("code", "fetch_suffix", "public_code", "public_suffix"):
        require(record[key] == expected[key], f"XMD {key} differs")


def mutate(directory, binary, system, isa, variant, root, record):
    original = binary.read_bytes()
    body = bytes.fromhex(record["code"] + record["fetch_suffix"])
    public = bytes.fromhex(record["public_code"] + record["public_suffix"])
    sha_image, _, constants = sha.expected_model(isa, variant, root)
    size, sites, _, outer, call, suffix = SITES[isa]
    relocation_byte = 1 if isa == "x86_64" else 2
    tests = [
        (body, 0, "XMD code differs"), (public, 0, "XMD public_code differs"),
        (public, call + relocation_byte, "XMD worker call target differs"),
        (sha_image, constants, "SHA-256 instructions or constants differ from Lean"),
        (DOMAIN, 0, "XMD domain bytes differ"),
    ]
    tests.extend((body, site + relocation_byte, "XMD SHA call target differs") for site in sites)
    if suffix:
        tests.extend(((body, size, "XMD fetch_suffix differs"), (public, outer, "XMD public_suffix differs")))
    for tag, (needle, offset, rejection) in enumerate(tests):
        position = original.find(needle)
        require(position >= 0 and original.find(needle, position + 1) < 0,
                "mutation bytes do not uniquely identify the linked region")
        poisoned = binary.with_name(binary.name + f".mutation-{tag}")
        index = position + offset
        poisoned.write_bytes(original[:index] + bytes([original[index] ^ 1]) + original[index + 1:])
        try:
            checked_capture(directory, poisoned, system, isa, variant, root, record)
        except ValueError as error:
            require(str(error).endswith(rejection), f"XMD mutation failed at another gate: {error}")
        else:
            raise ValueError(f"XMD linked mutation was accepted: {rejection}")


def model(records):
    def byte_array(value):
        raw = bytes.fromhex(value)
        lines = [", ".join(f"0x{byte:02x}" for byte in raw[i:i + 12]) for i in range(0, len(raw), 12)]
        return "#[\n    " + ",\n    ".join(lines) + "]" if lines else "#[]"

    result = [
        "namespace Crypto.BlsXmd.Profiles",
        "",
        "structure Linked where",
        "  entry : Nat",
        "  instructions : Array UInt8",
        "  fetchSuffix : Array UInt8",
        "  publicEntry : Nat",
        "  publicInstructions : Array UInt8",
        "  publicSuffix : Array UInt8",
        "  shaDelta : Int",
        "  domainDelta : Int",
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
                f"  publicEntry := {image['public_entry']}",
                f"  publicInstructions := {byte_array(image['public_code'])}",
                f"  publicSuffix := {byte_array(image['public_suffix'])}",
                f"  shaDelta := {image['sha_delta']}",
                f"  domainDelta := {image['domain_delta']}",
                "",
            ])
    return "\n".join(result + ["end Crypto.BlsXmd.Profiles", ""])


def check(build, root=ROOT, *, mutations=False):
    records = collect(build, root, mutations=mutations)
    require((root / PROFILE).read_text() == model(records), "XMD linked profile model differs")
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

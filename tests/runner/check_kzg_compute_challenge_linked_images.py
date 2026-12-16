#!/usr/bin/env python3
"""Bind compute_challenge to blob and G1 validation, SHA challenge and field serialization."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
import check_kzg_bit_reversal_linked_images as bit_reversal
import check_kzg_fr_inverse_linked_images as native
import check_kzg_blob_to_poly_linked_images as blob
import check_kzg_validate_g1_linked_images as point
import check_kzg_challenge_profiles as challenge
import check_kzg_fr_to_bytes_linked_images as encode
from check_bls_sk_to_pk_linked_images import public_entry
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_fp_neg_linked_images import chunks, relocs_at
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgComputeChallengeImage.lean"
SYMBOL = "crypto_kzg_compute_challenge"
CALLEES = (blob.ENTRY, point.LEAF, challenge.WRAPPER, encode.WRAPPER)
LAYOUT = {
    "arm64": ("arm64", 248, (80, 100, 136, 148)),
    "x86_64": ("x86", 204, (67, 86, 123, 139)),
    "riscv64": ("riscv", 244, (64, 80, 126, 144)),
}

# The parser receives a pointer to the number of fields.
POOLS = {"arm64": ((76, 1),), "x86_64": ((60, 6),), "riscv64": ((56, 11),)}
VALUES = (4096,)


def pool_data(code, entry, isa, read):
    pools = []
    for (site, reg), value in zip(POOLS[isa], VALUES):
        pointer = bit_reversal.input_address(
            lambda address, size: code[address - entry:address - entry + size], isa, entry + site, reg)
        require(pointer % 8 == 0 and read(pointer, 8) == value.to_bytes(8, "little"),
                f"incorrect compute-challenge argument buffer at offset {site:#x}")
        pools.append(pointer)
    if isa == "arm64":
        require(code[124:132] == bytes.fromhex("091580d24900a0f2"), "incorrect challenge capacity")
    return tuple(pools)


def provenance(obj, os_name, isa, code, pools, nm, objdump):
    _, size, sites = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (16 if isa == "riscv64" else 0)
    origin = public_entry(obj, os_name, nm, original_size, SYMBOL)
    text = bytes(object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated compute-challenge instructions")
    relocations = relocs_at(obj, origin, original_size, section, objdump)
    reconstructed = bytearray(code)
    symbols = roots.local_addresses(obj, nm)
    if isa == "riscv64":
        raw_sites = [site + 4 * index for index, site in enumerate(sites)]
        expected = [(raw, kind, target) for raw, callee in zip(raw_sites, CALLEES)
                    for kind, target in (("R_RISCV_CALL_PLT", callee), ("R_RISCV_RELAX", "*ABS*"))]
        for (site, reg), value in zip(POOLS[isa], VALUES):
            raw = site + 4 * sum(call < site for call in sites)
            reloc = {(off, kind): target for off, kind, target in relocations}
            hi = reloc.get((raw, "R_RISCV_PCREL_HI20"))
            lo = reloc.get((raw + 4, "R_RISCV_PCREL_LO12_I"))
            require(hi in symbols and lo in symbols and symbols[lo] == origin + raw,
                    f"{obj}: misplaced compute-challenge input relocation")
            address = symbols[hi]
            require(text[address:address + 8] == value.to_bytes(8, "little"),
                    f"{obj}: wrong source compute-challenge argument bytes")
            expected.extend(((raw, "R_RISCV_PCREL_HI20", hi), (raw, "R_RISCV_RELAX", "*ABS*"),
                             (raw + 4, "R_RISCV_PCREL_LO12_I", lo), (raw + 4, "R_RISCV_RELAX", "*ABS*")))
            blank = ((reg << 7 | 0x17).to_bytes(4, "little")
                     + (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little"))
            require(original[raw:raw + 8] == blank, f"{obj}: wrong compute-challenge input relocation placeholder")
            reconstructed[site:site + 8] = blank
        # Failure branches cross different numbers of relaxed JALs.
        for raw, site, kind, target, initial, resolved in (
            (44, 44, "R_RISCV_BRANCH", 196, "63605300", "63645308"),
            (72, 68, "R_RISCV_RVC_BRANCH", 166, "01e1", "29e9"),
            (92, 84, "R_RISCV_RVC_BRANCH", 228, "01e1", "41e1"),
        ):
            name = reloc.get((raw, kind))
            width = len(initial) // 2
            require(name in symbols and symbols[name] == origin + target and
                    original[raw:raw + width] == bytes.fromhex(initial) and
                    code[site:site + width] == bytes.fromhex(resolved),
                    f"{obj}: wrong failure branch at {site}")
            expected.append((raw, kind, name))
            reconstructed[site:site + width] = original[raw:raw + width]
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked_site in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong compute-challenge JAL relaxation placeholder")
            reconstructed[linked_site:linked_site + 4] = placeholder
    else:
        expected = []
        kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((os_name, isa))
        for site, callee in zip(sites, CALLEES):
            if kind:
                expected.append((site + int(isa == "x86_64"), kind, callee))
                placeholder = bytes.fromhex("00000094" if isa == "arm64" else "e800000000")
                require(original[site:site + len(placeholder)] == placeholder,
                        f"{obj}: wrong compute-challenge call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(native.call_target(original, origin, site, isa) == native.find_local(obj, callee, nm),
                        f"{obj}: resolved compute-challenge call reaches wrong local symbol")
        if (os_name, isa) == ("macos", "x86_64"):
            anchors = ("_crypto_kzg_recover_cells_and_kzg_proofs",)
            for (site, _), delta, anchor, value in zip(POOLS[isa], pools, anchors, VALUES):
                pos = site + 3
                expected.append((pos, "X86_64_RELOC_SIGNED", anchor))
                addend = int.from_bytes(original[pos:pos + 4], "little", signed=True)
                address = symbols[anchor] + addend
                require(address == origin + delta and text[address:address + 8] == value.to_bytes(8, "little"),
                        f"{obj}: wrong Mach-O compute-challenge input relocation addend")
                reconstructed[pos:pos + 4] = original[pos:pos + 4]
        else:
            require(pool_data(original, origin, isa, lambda address, length: text[address:address + length]) ==
                    tuple(origin + delta for delta in pools), f"{obj}: compute-challenge pool addresses differ")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected compute-challenge relocation")
    require(reconstructed == original, f"{obj}: compute-challenge image differs outside checked relocations")


def linked(executable, os_name, isa, nm, objdump, receipts, label):
    _, size, sites = LAYOUT[isa]
    entry = public_entry(executable, os_name, nm, size, SYMBOL)

    def read(address, length):
        return native.code_at(executable, os_name, isa, address, length, SYMBOL)

    code = read(entry, size)
    displacements = []
    sha = receipts[2][label]
    widths = (blob.LAYOUT[isa][1], point.SIZES[isa], challenge.SITES[isa][0], encode.LAYOUT[isa][2])
    hashes = (receipts[0]["instruction_sha256"], receipts[1]["wrapper_sha256"],
              native.digest(bytes.fromhex(sha["code"])), receipts[3]["instruction_sha256"])
    for callee, width, site, digest in zip(CALLEES, widths, sites, hashes, strict=True):
        address = native.find_local(executable, callee, nm, width if os_name == "linux" else None)
        require(native.call_target(code, entry, site, isa) == address and
                native.digest(read(address, width)) == digest,
                f"{executable}: wrong linked {callee} call")
        if callee == challenge.WRAPPER:
            require(address == sha["entry"], f"{executable}: challenge placement differs")
        displacements.append(address - entry)
    pools = tuple(address - entry for address in pool_data(code, entry, isa, read))
    suffix = read(entry + size, 2) if isa == "riscv64" else b""
    if isa == "riscv64":
        require(suffix == bytes.fromhex("1300"), f"{executable}: compute-challenge return fetch suffix differs")
    return code, (chunks(executable, entry, code, isa, objdump), *displacements, pools, suffix)


def image_source(models):
    output = ["namespace Crypto.Kzg.ComputeChallenge"]
    for isa, model in models.items():
        prefix, _, calls = LAYOUT[isa.removesuffix("-sha")]
        if isa.endswith("-sha"):
            prefix += "Sha"
        instructions, parse_delta, validate_delta, hash_delta, encode_delta, pools, suffix = model
        output += ["", f"def {prefix}ParseDelta : Int := {parse_delta}",
                   f"def {prefix}ValidateDelta : Int := {validate_delta}",
                   f"def {prefix}HashDelta : Int := {hash_delta}",
                   f"def {prefix}EncodeDelta : Int := {encode_delta}",
                   f"def {prefix}ParseCall : Nat := {calls[0]}",
                   f"def {prefix}ValidateCall : Nat := {calls[1]}",
                   f"def {prefix}HashCall : Nat := {calls[2]}",
                   f"def {prefix}EncodeCall : Nat := {calls[3]}",
                   f"def {prefix}CountDelta : Int := {pools[0]}",
                   *([f"def {prefix}FetchSuffix : Array UInt8 := #[{', '.join(f'0x{byte:02x}' for byte in suffix)}]"] if suffix else []),
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in op) + "]" for op in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.ComputeChallenge", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    tools = dict(objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = (pool.submit(blob.check, build, nm, root), pool.submit(point.check, build, nm, root),
                pool.submit(challenge.check, build, root), pool.submit(encode.check, build, nm, root, **tools))
        parsed, validated, hashed, encoded = (job.result() for job in jobs)
    require(parsed.keys() == validated.keys() == hashed.keys() == encoded.keys(), "child target mismatch")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-compute-challenge-linked-") as directory:
        for target in parsed:
            receipts = (parsed[target], validated[target], hashed[target], encoded[target])
            os_name, isa = target.removesuffix("-sha").split("-", 1)
            variant = "-sha" if target.endswith("-sha") else ""
            member_name = "bls12381x.o" if variant and isa == "x86_64" else native.MEMBER
            tool = {"linux": lld, "windows": lld_link, "macos": ld64}[os_name]
            folder = build / f"{os_name}-{isa}"
            archive = folder / f"libasm-crypto{variant}.a"
            obj = folder / member_name
            source, member = archive.read_bytes(), obj.read_bytes()
            public = "_" + SYMBOL if os_name == "macos" else SYMBOL
            indexed = archive_binding(os_name, source, member, public.encode(), member_name)
            executable = Path(directory) / target
            subprocess.run(native.link_command(tool, os_name, isa, public, executable, archive), check=True)
            code, model = linked(executable, os_name, isa, nm, objdump, receipts, "probe")
            profile = isa + variant if isa == "x86_64" else isa
            require(models.setdefault(profile, model) == model, f"{target}: compute-challenge executable differs within profile")
            provenance(obj, os_name, isa, code, model[-2], nm, objdump)
            require(all(item["archive_sha256"] == native.digest(source) and
                        item["object_sha256"] == native.digest(member)
                        for item in receipts),
                    f"{target}: parent and child archive bindings differ")
            evidence = {"archive_member_entry": indexed, "archive_sha256": native.digest(source),
                        "object_sha256": native.digest(member), "instruction_sha256": native.digest(code),
                        "relink_sha256": native.digest(executable.read_bytes()),
                        "count": VALUES[0], "callee_blob": parsed[target],
                        "callee_validate": validated[target], "callee_hash": hashed[target],
                        "callee_encode": encoded[target]}
            if isa == "riscv64":
                evidence["return_fetch_suffix"] = model[-1].hex()
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(linked(runner, os_name, isa, nm, objdump, receipts, "runner")[1] == model,
                        f"{target}: linked runner compute-challenge differs")
                evidence["runner_sha256"] = native.digest(runner.read_bytes())
            results[target] = evidence
    return results, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "compute-challenge executable image differs")
    return receipts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--derive-image", type=Path)
    options = parser.parse_args()
    if options.derive_image:
        receipts, models = verify(options.build, "llvm-nm", ROOT)
        options.derive_image.write_text(image_source(models))
    else:
        receipts = check(options.build, "llvm-nm", ROOT)
    print(json.dumps(receipts, indent=2, sort_keys=True))

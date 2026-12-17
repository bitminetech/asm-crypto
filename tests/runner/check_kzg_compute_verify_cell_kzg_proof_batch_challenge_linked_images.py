#!/usr/bin/env python3
"""Bind compute_verify_cell_kzg_proof_batch_challenge to list validation, cell parsing, transcript hashing and field serialization."""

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
import check_kzg_cell_challenge_profiles as challenge
import check_kzg_cell_indices_linked_images as indices
import check_kzg_fr_to_bytes_linked_images as encode
from check_bls_sk_to_pk_linked_images import public_entry
import check_kzg_roots_of_unity_linked_images as roots
from check_bls_fp_neg_linked_images import chunks, relocs_at
from check_x25519_add_linked_images import archive_binding, object_text

ROOT = Path(__file__).resolve().parents[2]
IMAGE = "lean/Models/KzgComputeVerifyCellKzgProofBatchChallengeImage.lean"
SYMBOL = "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge"
CALLEES = (point.LEAF, indices.SYMBOL, point.LEAF, blob.ENTRY, challenge.WRAPPER, encode.WRAPPER)
LAYOUT = {
    "arm64": ("arm64", 624, (220, 276, 308, 348, 412, 428)),
    "x86_64": ("x86", 605, (232, 292, 338, 405, 461, 480)),
    "riscv64": ("riscv", 582, (202, 244, 270, 306, 374, 386)),
}

# The parser receives a pointer to the number of fields.
POOLS = {"arm64": ((344, 1),), "x86_64": ((398, 6),), "riscv64": ((298, 11),)}
VALUES = (64,)


def pool_data(code, entry, isa, read):
    pools = []
    for (site, reg), value in zip(POOLS[isa], VALUES):
        pointer = bit_reversal.input_address(
            lambda address, size: code[address - entry:address - entry + size], isa, entry + site, reg)
        require(pointer % 8 == 0 and read(pointer, 8) == value.to_bytes(8, "little"),
                f"incorrect cell batch challenge argument buffer at offset {site:#x}")
        pools.append(pointer)
    return tuple(pools)


def provenance(obj, os_name, isa, code, pools, nm, objdump):
    _, size, sites = LAYOUT[isa]
    section = "__text" if os_name == "macos" else ".text"
    original_size = size + (24 if isa == "riscv64" else 0)
    origin = public_entry(obj, os_name, nm, original_size, SYMBOL)
    text = bytes(object_text(objdump, obj, section))
    original = text[origin:origin + original_size]
    require(len(original) == original_size, f"{obj}: truncated cell batch challenge instructions")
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
                    f"{obj}: misplaced cell batch challenge input relocation")
            address = symbols[hi]
            require(text[address:address + 8] == value.to_bytes(8, "little"),
                    f"{obj}: wrong source cell batch challenge argument bytes")
            expected.extend(((raw, "R_RISCV_PCREL_HI20", hi), (raw, "R_RISCV_RELAX", "*ABS*"),
                             (raw + 4, "R_RISCV_PCREL_LO12_I", lo), (raw + 4, "R_RISCV_RELAX", "*ABS*")))
            blank = ((reg << 7 | 0x17).to_bytes(4, "little")
                     + (reg << 15 | reg << 7 | 0x13).to_bytes(4, "little"))
            require(original[raw:raw + 8] == blank, f"{obj}: wrong cell batch challenge input relocation placeholder")
            reconstructed[site:site + 8] = blank
        # Failure branches cross different numbers of relaxed JALs.
        for raw, site, kind, target, initial, resolved in (
            (68, 68, "R_RISCV_BRANCH", 446, "63605300", "63615316"),
            (78, 78, "R_RISCV_BRANCH", 478, "63909201", "639c9217"),
            (86, 86, "R_RISCV_BRANCH", 478, "63909201", "63989217"),
            (94, 94, "R_RISCV_BRANCH", 478, "63909201", "63949217"),
            (166, 166, "R_RISCV_BRANCH", 218, "63708d01", "63788d03"),
            (210, 206, "R_RISCV_BRANCH", 510, "63100500", "631c0510"),
            (216, 212, "R_RISCV_RVC_JUMP", 166, "01a0", "c9bf"),
            (220, 216, "R_RISCV_BRANCH", 242, "63709301", "637b9301"),
            (234, 230, "R_RISCV_BRANCH", 542, "63f08301", "63f08313"),
            (240, 236, "R_RISCV_RVC_JUMP", 220, "01a0", "f5b7"),
            (256, 248, "R_RISCV_RVC_BRANCH", 416, "01e1", "41e9"),
            (260, 252, "R_RISCV_BRANCH", 294, "63709d01", "637f9d01"),
            (286, 274, "R_RISCV_BRANCH", 574, "63100500", "631a0510"),
            (292, 280, "R_RISCV_RVC_JUMP", 260, "01a0", "d5b7"),
            (296, 284, "R_RISCV_BRANCH", 332, "63709d01", "63709d03"),
            (326, 310, "R_RISCV_RVC_BRANCH", 416, "01e1", "29e9"),
            (330, 314, "R_RISCV_RVC_JUMP", 296, "01a0", "cdb7"),
            (398, 378, "R_RISCV_RVC_BRANCH", 416, "01e1", "19e5"),
        ):
            name = reloc.get((raw, kind))
            width = len(initial) // 2
            require(name in symbols and symbols[name] == origin + target and
                    original[raw:raw + width] == bytes.fromhex(initial) and
                    code[site:site + width] == bytes.fromhex(resolved),
                    f"{obj}: wrong control transfer at {site}")
            expected.append((raw, kind, name))
            reconstructed[site:site + width] = original[raw:raw + width]
        placeholder = bytes.fromhex("97000000e7800000")
        for raw, linked_site in reversed(list(zip(raw_sites, sites))):
            require(original[raw:raw + 8] == placeholder, f"{obj}: wrong cell batch challenge JAL relaxation placeholder")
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
                        f"{obj}: wrong cell batch challenge call relocation placeholder")
                reconstructed[site:site + len(placeholder)] = placeholder
            else:
                require(native.call_target(original, origin, site, isa) == native.find_local(obj, callee, nm),
                        f"{obj}: resolved cell batch challenge call reaches wrong local symbol")
        if (os_name, isa) == ("macos", "x86_64"):
            anchors = ("_crypto_kzg_recover_cells_and_kzg_proofs",)
            for (site, _), delta, anchor, value in zip(POOLS[isa], pools, anchors, VALUES):
                pos = site + 3
                expected.append((pos, "X86_64_RELOC_SIGNED", anchor))
                addend = int.from_bytes(original[pos:pos + 4], "little", signed=True)
                address = symbols[anchor] + addend
                require(address == origin + delta and text[address:address + 8] == value.to_bytes(8, "little"),
                        f"{obj}: wrong Mach-O cell batch challenge input relocation addend")
                reconstructed[pos:pos + 4] = original[pos:pos + 4]
        else:
            require(pool_data(original, origin, isa, lambda address, length: text[address:address + length]) ==
                    tuple(origin + delta for delta in pools), f"{obj}: cell batch challenge pool addresses differ")
    require(sorted(relocations) == sorted(expected), f"{obj}: unexpected cell batch challenge relocation")
    require(reconstructed == original, f"{obj}: cell batch challenge image differs outside checked relocations")


def linked(executable, os_name, isa, nm, objdump, receipts, label):
    _, size, sites = LAYOUT[isa]
    entry = public_entry(executable, os_name, nm, size, SYMBOL)

    def read(address, length):
        return native.code_at(executable, os_name, isa, address, length, SYMBOL)

    code = read(entry, size)
    displacements = []
    sha = receipts[2][label]
    index = receipts[4]["relink" if label == "probe" else label]
    widths = (point.SIZES[isa], indices.TARGETS[isa][1], point.SIZES[isa], blob.LAYOUT[isa][1],
              challenge.SITES[isa][0], encode.LAYOUT[isa][2])
    hashes = (receipts[1]["wrapper_sha256"], index["instruction_sha256"],
              receipts[1]["wrapper_sha256"], receipts[0]["instruction_sha256"],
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
        require(suffix == bytes.fromhex("1300"), f"{executable}: cell batch challenge return fetch suffix differs")
    return code, (chunks(executable, entry, code, isa, objdump), *displacements, pools, suffix)


def image_source(models):
    output = ["namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge"]
    for isa, model in models.items():
        prefix, _, calls = LAYOUT[isa.removesuffix("-sha")]
        if isa.endswith("-sha"):
            prefix += "Sha"
        instructions, validate_delta, indices_delta, proof_delta, parse_delta, hash_delta, encode_delta, pools, suffix = model
        require(proof_delta == validate_delta, "proof and commitment target mismatch")
        output += ["", f"def {prefix}ParseDelta : Int := {parse_delta}",
                   f"def {prefix}IndicesDelta : Int := {indices_delta}",
                   f"def {prefix}ValidateDelta : Int := {validate_delta}",
                   f"def {prefix}HashDelta : Int := {hash_delta}",
                   f"def {prefix}EncodeDelta : Int := {encode_delta}",
                   f"def {prefix}ValidateCall : Nat := {calls[0]}",
                   f"def {prefix}IndicesCall : Nat := {calls[1]}",
                   f"def {prefix}ProofCall : Nat := {calls[2]}",
                   f"def {prefix}ParseCall : Nat := {calls[3]}",
                   f"def {prefix}HashCall : Nat := {calls[4]}",
                   f"def {prefix}EncodeCall : Nat := {calls[5]}",
                   f"def {prefix}CountDelta : Int := {pools[0]}",
                   *([f"def {prefix}FetchSuffix : Array UInt8 := #[{', '.join(f'0x{byte:02x}' for byte in suffix)}]"] if suffix else []),
                   f"def {prefix}Instructions : List (Array UInt8) := [",
                   ",\n".join("  #[" + ", ".join(f"0x{byte:02x}" for byte in op) + "]" for op in instructions),
                   "]"]
    return "\n".join(output + ["", "end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge", ""])


def verify(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    tools = dict(objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=5) as pool:
        jobs = (pool.submit(blob.check, build, nm, root), pool.submit(point.check, build, nm, root),
                pool.submit(challenge.check, build, root), pool.submit(encode.check, build, nm, root, **tools),
                pool.submit(indices.check, build, nm, root))
        parsed, validated, hashed, encoded, checked = (job.result() for job in jobs)
    require(parsed.keys() == validated.keys() == hashed.keys() == encoded.keys() == checked.keys(), "child target mismatch")
    results, models = {}, {}
    with TemporaryDirectory(prefix="kzg-cell-batch-challenge-linked-") as directory:
        for target in parsed:
            receipts = (parsed[target], validated[target], hashed[target], encoded[target], checked[target])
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
            require(models.setdefault(profile, model) == model, f"{target}: cell batch challenge executable differs within profile")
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
                        "callee_encode": encoded[target], "callee_indices": checked[target]}
            if isa == "riscv64":
                evidence["return_fetch_suffix"] = model[-1].hex()
            if os_name != "macos":
                runner = folder / f"runner{variant}{'.exe' if os_name == 'windows' else ''}"
                require(linked(runner, os_name, isa, nm, objdump, receipts, "runner")[1] == model,
                        f"{target}: linked runner cell batch challenge differs")
                evidence["runner_sha256"] = native.digest(runner.read_bytes())
            results[target] = evidence
    return results, models


def check(build, nm, root):
    receipts, models = verify(build, nm, root)
    require((root / IMAGE).read_text() == image_source(models), "cell batch challenge executable image differs")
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

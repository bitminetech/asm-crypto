#!/usr/bin/env python3
"""Extract KZG wrapper images and check every direct call on 13 profiles.

Check object relocations, literal pools and direct callee bytes. Composing
the callee contracts into wrapper executions remains a separate proof obligation.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import require
from check_bls_g1_neg_linked_images import lean_arrays
from kzg_batch_provenance import pool_data, provenance
from check_bls_fp_pow_linked_images import calls, chunks, data_at
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_kzg_challenge_profiles import nm, sha

ROOT = Path(__file__).resolve().parents[2]
ISAS = ("arm64", "x86_64", "riscv64")
ENTRIES = {
    "KzgVerifyBlobKzgProofBatch": ("crypto_kzg_verify_blob_kzg_proof_batch", (1608, 2368, 1404),
        """kzg_validate_g1 kzg_blob_to_poly kzg_challenge kzg_evaluate kzg_validate_g1
        kzg_fr_to_bytes kzg_fr_to_bytes sha256 kzg_fr_from_digest kzg_fr_mul kzg_g1_lincomb
        kzg_fr_mul kzg_g1_lincomb kzg_fr_neg kzg_fr_canonical bls_g1_mul bls_g1_add
        kzg_g1_lincomb bls_g2_neg bls_g1_add bls_pairing_check"""),
    "KzgVerifyCellKzgProofBatch": ("crypto_kzg_verify_cell_kzg_proof_batch", (1904, 2373, 1382),
        """kzg_check_cell_indices kzg_validate_g1 kzg_blob_to_poly kzg_validate_g1 kzg_cell_challenge
        kzg_fr_mul kzg_g1_lincomb kzg_fr_add kzg_g1_lincomb kzg_roots_of_unity kzg_bit_reversal
        kzg_interpolate kzg_fr_mul kzg_fr_add kzg_g1_lincomb kzg_fr_pow kzg_fr_mul kzg_g1_lincomb
        bls_g1_neg bls_g1_add bls_g1_add bls_g2_neg bls_pairing_check"""),
    "KzgRecoverCellsAndKzgProofs": ("crypto_kzg_recover_cells_and_kzg_proofs", (1264, 1428, 1238),
        """kzg_check_cell_indices kzg_blob_to_poly kzg_roots_of_unity kzg_bit_reversal kzg_roots_of_unity
        kzg_fr_mul kzg_fr_sub kzg_fr_mul kzg_fr_neg kzg_fft kzg_fr_mul kzg_fft kzg_coset_fft
        kzg_coset_fft kzg_batch_inverse kzg_fr_mul kzg_coset_fft kzg_fk20"""),
}


CALLEES = {
    "bls_g1_add": "BlsG1AddStandard", "bls_g1_mul": "BlsG1MulProfile",
    "bls_g2_neg": "BlsG2Neg", "bls_pairing_check": "BlsPairingCheck",
    "kzg_batch_inverse": "KzgBatchInverse", "kzg_bit_reversal": "KzgBitReversal",
    "kzg_blob_to_poly": "KzgBlobToPoly", "kzg_check_cell_indices": "KzgCellIndices",
    "kzg_coset_fft": "KzgCosetFft", "kzg_evaluate": "KzgEvaluate", "kzg_fft": "KzgFft", "kzg_fk20": "KzgFk20",
    "kzg_fr_add": "KzgFrAdd", "kzg_fr_canonical": "KzgFrCanonical", "kzg_fr_from_digest": "KzgFrFromDigest",
    "kzg_fr_mul": "KzgFrMul", "kzg_fr_neg": "KzgFrNeg", "kzg_fr_pow": "KzgFrPow",
    "kzg_fr_sub": "KzgFrSub", "kzg_fr_to_bytes": "KzgFrToBytes", "kzg_g1_lincomb": "KzgG1Lincomb",
    "kzg_interpolate": "KzgInterpolate", "kzg_roots_of_unity": "KzgRootsOfUnityQualified",
    "kzg_validate_g1": "KzgValidateG1",
}


def model_bytes(source, field):
    require(source.count(field) == 1, f"missing or duplicate model field {field}")
    rows = source.split(field)[1].split("]")[0] if "List (" not in field else source.split(field)[1].split("\n]")[0]
    raw = bytes(int(b, 16) for b in re.findall(r"0x[0-9a-fA-F]{2}", rows))
    require(raw, f"empty model field {field}")
    return raw


def callee_model(name, isa, target, role, root=ROOT):
    if name == "bls_g1_neg":
        root = root / "lean/Proofs/BlsG1Neg"
        if isa != "x86_64":
            return b"".join(lean_arrays(root / (isa.upper() + "ActualCode.lean"), "image"))
        path = root / "X86Profiles.lean"
        branches = re.search(r"if accelerated then #\[([^\]]+)\] else #\[([^\]]+)\]", path.read_text())
        require(branches, "missing G1 negation profile call")
        call = bytes(int(x, 16) for x in branches[1 if target.endswith("-sha") else 2].split(","))
        return b"".join(lean_arrays(path, "commonPrefix") + [call] + lean_arrays(path, "suffix"))
    if name in ("kzg_challenge", "kzg_cell_challenge"):
        stem = "KzgCellChallenge" if name == "kzg_cell_challenge" else "KzgChallenge"
        source = (root / "lean/Models" / (stem + "Profiles.lean")).read_text()
        field = f'def {target.replace("-", "_")}_{role} : Linked where'
        require(source.count(field) == 1, f"missing {stem} {field}")
        source = source.split(field)[1].split("\ndef ")[0]
        return model_bytes(source, "  instructions := #[")
    stem = CALLEES[name]
    source = (root / "lean/Models" / (stem + "Image.lean")).read_text()
    if stem == "KzgCellIndices":
        source = source.split("namespace " + isa.upper() + "\n")[1].split("\nend ")[0]
        field = "instructions"
    else:
        prefix = {"x86_64": "x86", "arm64": "arm64", "riscv64": "riscv"}[isa]
        if isa == "x86_64" and target.endswith("-sha"):
            for feature in ("ADX", "Sha"):
                if f"def x86{feature}Instructions " in source:
                    prefix += feature
                    break
        field = prefix + "Instructions"
    return model_bytes(source, f"def {field} : List (Array UInt8) := [")


def check_callees(binary, system, isa, target, role, symbols, *, root=ROOT, stems=None):
    result = {}
    names = {n for stem in (ENTRIES if stems is None else stems) for n in ENTRIES[stem][2].split()} - {"sha256"}
    for name in sorted(names):
        entry = symbols["crypto_" + name][0]
        expected = callee_model(name, isa, target, role, root)
        raw = data_at(binary, system, isa, entry, len(expected))
        require(raw == expected, f"{target} {role}: {name} differs from callee model")
        result[name] = {"entry": entry, "size": len(expected), "sha256": BINDER.sha256(raw)}
    return result


def inspect(binary, system, isa, stem, symbols):
    name, sizes, targets = ENTRIES[stem]
    size = sizes[ISAS.index(isa)]
    base, visibility = symbols[name]
    require(visibility == "T" and base % 16 == 0, f"{binary}: invalid {name} entry")
    raw = data_at(binary, system, isa, base, size)
    code = chunks(binary, base, raw, isa, "llvm-objdump")
    edges = calls(code, base, isa)
    names = ["crypto_" + n for n in targets.split()]
    require([dest for _, dest in edges] == [symbols[n][0] for n in names],
            f"{binary}: {name} call graph differs")
    suffix = data_at(binary, system, isa, base + size, 2) if isa == "riscv64" else b""
    info = {"entry": base, "code_sha256": BINDER.sha256(raw), "suffix": suffix.hex(),
            "calls": [(off, n, addr - base) for n, (off, addr) in zip(names, edges, strict=True)]}
    info["literal_deltas"] = pool_data(isa, stem, raw, base,
        lambda address, length: data_at(binary, system, isa, address, length))
    return code, info


def collect(profile, scratch, *, root, build, stems):
    system, isa, variant = profile
    target = f"{system}-{isa}{variant}"
    directory = build / f"{system}-{isa}"
    archive = directory / f"libasm-crypto{variant}.a"
    member = "bls12381x.o" if isa == "x86_64" and variant else "bls12381.o"
    obj = (directory / member).read_bytes()
    library = archive.read_bytes()
    require(subprocess.check_output(["llvm-ar", "p", archive, member]) == obj, f"{target}: archive member")
    symbol = "_" if system == "macos" else ""
    exports = [symbol + ENTRIES[stem][0] for stem in stems]
    indices = [BINDER.archive_binding(system, library, obj, name.encode(), member) for name in exports]
    require(len(set(indices)) == 1, f"{target}: inconsistent export bindings")
    report = {"object_sha256": BINDER.sha256(obj), "archive_sha256": BINDER.sha256(library),
              "archive_member_entry": indices[0]}
    probe = scratch / target
    relink(isa, system, archive, probe, exports[0], "ld.lld", "lld-link", "ld64.lld")
    binaries = {"probe": probe}
    if system != "macos":
        binaries["runner"] = directory / ("runner" + variant + (".exe" if system == "windows" else ""))
    images = {}
    for role, binary in binaries.items():
        symbols = nm(binary)
        record = {"binary_sha256": BINDER.sha256(binary.read_bytes()),
                  "sha256_binding": sha.check_target(directory, binary, system, isa, variant, root, "llvm-nm")}
        record["callees"] = check_callees(binary, system, isa, target, role, symbols, root=root, stems=stems)
        for stem in stems:
            code, info = inspect(binary, system, isa, stem, symbols)
            if role == "probe":
                info["object"] = provenance(directory / member, system, isa, ENTRIES[stem][0], stem, code, info)
            record[stem] = info
            images[stem, role] = (code, info)
        report[role] = record
    return target, isa, variant, report, images


def source(stem, rows):
    ns = "Crypto." + stem + ".Image"
    lines = [f"namespace {ns}", ""]
    for isa, variant, prefix in (("arm64", "", "arm64"), ("x86_64", "", "x86"),
                                 ("x86_64", "-sha", "x86ADX"), ("riscv64", "", "riscv")):
        linked = [(target + "-" + role, pair)
                  for target, arch, feature, _, images in rows
                  if arch == isa and (arch != "x86_64" or variant == feature)
                  for (key, role), pair in images.items() if key == stem]
        code, info = linked[0][1]
        sites = info["calls"]
        lines.append(f"def {prefix}Calls : List (Nat × String × Int) := [")
        lines.extend(f'  ({off}, "{name}", {delta}),' for off, name, delta in sites)
        lines += ["]", "", f"def {prefix}Instructions : List (Array UInt8) := ["]
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in insn) + "]," for insn in code)
        lines += ["]", ""]
        if isa == "riscv64":
            lines.append(f'def riscvFetchSuffix : Array UInt8 := #{list(bytes.fromhex(info["suffix"]))}')
        # Only SHA is in another archive member. Pin its exact encoded call at
        # every placement, including the runner, and compare every other byte.
        external = [off for off, name, _ in sites if name == "crypto_sha256"]
        if external:
            index = next(i for i in range(len(code)) if sum(map(len, code[:i])) == external[0])
            lines += [f"def {prefix}ShaIndex : Nat := {index}",
                      f"def {prefix}ShaCalls : List (String × Int × Array UInt8) := ["]
        for label, (insns, row) in linked:
            require(info["suffix"] == row["suffix"], f"{label}: fetch suffix differs")
            if external:
                require(insns[:index] == code[:index] and insns[index+1:] == code[index+1:],
                        f"{label}: wrapper differs outside SHA call")
                delta = next(d for off, name, d in row["calls"] if name == "crypto_sha256")
                lines.append(f'  ("{label}", {delta}, #{list(insns[index])}),')
            else:
                require(insns == code, f"{label}: {stem} wrapper differs")
        if external:
            lines += ["]", ""]
    return "\n".join(lines + [f"end {ns}", ""])


def check(write=False, *, root=ROOT, build=None, stem=None):
    stems = (stem,) if stem is not None else tuple(ENTRIES)
    build = root / "build" if build is None else build
    profiles = [(system, isa, variant) for isa in ISAS
                for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))
                for variant in (("",) if isa == "riscv64" else ("", "-sha"))]
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=13) as pool:
        rows = list(pool.map(lambda profile: collect(profile, Path(tmp), root=root, build=build, stems=stems), profiles))
    for stem in stems:
        path = root / "lean/Models" / (stem + "Image.lean")
        model = source(stem, rows)
        if write:
            path.write_text(model)
        else:
            require(path.read_text() == model, f"{stem}: linked image differs")
    return {target: record for target, _, _, record, _ in rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-models", action="store_true")
    parser.add_argument("--stem", choices=tuple(ENTRIES))
    args = parser.parse_args()
    print(json.dumps(check(args.write_models, stem=args.stem), indent=2, sort_keys=True))

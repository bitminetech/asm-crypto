#!/usr/bin/env python3
"""Bind the signing entry, DST and four calls on all seven targets."""
import argparse
import json
from pathlib import Path
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_bls_hash_to_g2_point_linked_images as point
import check_bls_secret_key_linked_images as secret
import check_bls_g2_mul_linked_images as multiply
import check_bls_g2_compress_linked_images as compress
from check_bls_sk_to_pk_linked_images import public_entry
from check_bls_g2_uncompress_linked_images import branch_target
from check_bls_fp_pow_linked_images import RV_ABSOLUTE_CALL
from check_bls_fp_sub_linked_images import signed
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, relink
from check_bls_fp_pow_linked_images import data_at, local_symbols
from check_bls_fp_sub_linked_images import chunks, relocs_at
from check_kzg_fr_inverse_linked_images import call_target, find_local

ROOT = Path(__file__).resolve().parents[2]
IMAGE = Path("lean/Models/BlsSignImage.lean")
ENTRY = "crypto_bls_sign"
SIZES = {"arm64": 0xD8, "x86_64": 0xA9, "riscv64": 0xAE}
MUL = "crypto_bls_g2_mul"
CALL_ORDER = (secret.ENTRY, point.ENTRY, MUL, compress.ENTRY)
RETURN_SUFFIX = bytes.fromhex("0100")
RV_BRANCHES = {0x30: "R_RISCV_RVC_BRANCH", 0x3E: "R_RISCV_BRANCH", 0x5E: "R_RISCV_RVC_BRANCH"}
TAG = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
DST = b"".join(n.to_bytes(8, "little") for n in (72, 24, len(TAG))) + TAG


def tag_delta(raw, isa):
    def word(site):
        return int.from_bytes(raw[site:site+4], "little")

    if isa == "arm64":
        op = word(0x60)
        require(op & 0x9f00001f == 0x10000001, "expected ADR x1 to DST")
        return 0x60 + signed(((op >> 5) & 0x7ffff) << 2 | ((op >> 29) & 3), 21)
    if isa == "x86_64":
        require(raw[0x43:0x46] == bytes.fromhex("488d35"), "expected DST load into RSI")
        return 0x4a + signed(word(0x46), 32)
    hi, lo = word(0x44), word(0x48)
    require(hi & 0xfff == 0x597 and lo & 0xfffff == 0x58593, "expected AUIPC/ADDI for a1")
    return 0x44 + signed(hi & 0xfffff000, 32) + signed(lo >> 20, 12)


def exported(path, nm, size):
    flags = "-anS" if size else "-an"
    rows = [l.split() for l in subprocess.check_output([nm, flags, path], text=True).splitlines()]
    matches = [row for row in rows if row and row[-1].removeprefix("_") == ENTRY]
    require(len(matches) == 1 and matches[0][-2] == "T", f"{path}: expected one public {ENTRY}")
    if size:
        require(len(matches[0]) == 4 and int(matches[0][1], 16) == size, f"{path}: incorrect export size")
    return int(matches[0][0], 16)


def inspect(path, platform, isa, reports, nm, objdump):
    size = SIZES[isa]
    entry = exported(path, nm, size if platform == "linux" else None)
    code = chunks(path, entry, data_at(path, platform, isa, entry, size), isa, objdump)
    destinations = {}
    sizes = (secret.LAYOUT[isa][2], point.SIZES[isa], multiply.SIZES[isa], compress.SIZES[isa])
    for name, width in zip(CALL_ORDER, sizes, strict=True):
        if name == compress.ENTRY:
            address = public_entry(path, platform, nm, width, name)
        else:
            address = find_local(path, name, nm, width if platform == "linux" else None)
        raw = data_at(path, platform, isa, address, width)
        require(BINDER.sha256(raw) == reports[name]["code_sha256"], f"{path}: wrong {name} implementation")
        if name == secret.ENTRY:
            offset = secret.modulus_address(raw, address, isa) - address
            require(offset == reports[name]["modulus_offset"] and
                    data_at(path, platform, isa, address + offset, 32) == secret.MODULUS,
                    f"{path}: wrong secret-key modulus")
        destinations[name] = address
    delta = tag_delta(b"".join(code), isa)
    require((entry + delta) % 8 == 0 and data_at(path, platform, isa, entry + delta, len(DST)) == DST,
            f"{path}: wrong signing DST")
    edges = calls(code, entry, isa)
    require([target for _, target in edges] == [destinations[name] for name in CALL_ORDER], f"{path}: incorrect BLS signing calls")
    if isa == "riscv64":
        require(data_at(path, platform, isa, entry + SIZES[isa], 2) == RETURN_SUFFIX,
                f"{path}: wrong return fetch suffix")
    return code, [site for site, _ in edges], [address - entry for address in destinations.values()], delta


def verify_riscv(obj, raw, linked, start, sites, relocs, symbols, text):
    branches = RV_BRANCHES
    targets_by_site = CALL_ORDER
    source_sites = [site + 4 * index for index, site in enumerate(sites)]
    def relaxed(site):
        return site - 4 * sum(call < site for call in source_sites)

    expected = list(branches.items())
    patched = bytearray(linked)
    targets = {(offset, kind): name for offset, kind, name in relocs}
    expected.extend(((0x48, "R_RISCV_PCREL_HI20"), (0x48, "R_RISCV_RELAX"),
                     (0x4c, "R_RISCV_PCREL_LO12_I"), (0x4c, "R_RISCV_RELAX")))
    address = symbols[targets[0x48, "R_RISCV_PCREL_HI20"]]
    require(symbols[targets[0x4c, "R_RISCV_PCREL_LO12_I"]] == start + 0x48 and
            text[address:address + len(DST)] == DST, f"{obj}: incorrect DST relocation")
    patched[0x44:0x4c] = bytes.fromhex("9705000093850500")
    for offset, kind in branches.items():
        site = relaxed(offset)
        target, width, mask = branch_target(linked, site, kind)
        require(target == relaxed(symbols[targets[(offset, kind)]] - start), f"{obj}: incorrect local branch")
        word = int.from_bytes(linked[site:site + width], "little")
        patched[site:site + width] = (word & ~mask).to_bytes(width, "little")
    for source, site, target in reversed(list(zip(source_sites, sites, targets_by_site, strict=True))):
        expected.extend(((source, "R_RISCV_CALL_PLT"), (source, "R_RISCV_RELAX")))
        require(targets[(source, "R_RISCV_CALL_PLT")] == target, f"{obj}: incorrect callable relocation")
        patched[site:site + 4] = RV_ABSOLUTE_CALL
    require(sorted(targets) == sorted(expected) and len(targets) == len(relocs) and
            all(name == "*ABS*" for _, kind, name in relocs if kind == "R_RISCV_RELAX"),
            f"{obj}: unexpected RISC-V relocations")
    require(patched == raw, f"{obj}: RISC-V instructions differ outside checked relocations")


def verify_object(obj, platform, isa, model, nm, objdump):
    code, sites, _, delta = model
    size = SIZES[isa] + (4 * len(sites) if isa == "riscv64" else 0)
    start = exported(obj, nm, size if platform == "linux" else None)
    section = "__text" if platform == "macos" else ".text"
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[start:start + size]
    linked = b"".join(code)
    relocs = relocs_at(obj, start, size, section, objdump)
    symbols = local_symbols(obj, nm)
    if isa == "riscv64":
        verify_riscv(obj, raw, linked, start, sites, relocs, symbols, text)
        return
    patched = bytearray(linked)
    expected = []
    if platform == "macos" and isa == "x86_64":
        # Mach-O uses a signed relocation from the preceding public symbol.
        anchor = "_crypto_kzg_recover_cells_and_kzg_proofs"
        expected.append((0x46, "X86_64_RELOC_SIGNED", anchor))
        address = symbols[anchor] + int.from_bytes(raw[0x46:0x4a], "little", signed=True)
        require(address == start + delta, f"{obj}: incorrect DST relocation addend")
        patched[0x46:0x4a] = raw[0x46:0x4a]
    else:
        require(tag_delta(raw, isa) == delta, f"{obj}: incorrect signing DST reference")
    require(text[start + delta:start + delta + len(DST)] == DST, f"{obj}: incorrect signing DST")
    call_kind = {("windows", "arm64"): "IMAGE_REL_ARM64_BRANCH26",
                 ("windows", "x86_64"): "IMAGE_REL_AMD64_REL32",
                 ("macos", "x86_64"): "X86_64_RELOC_BRANCH"}.get((platform, isa))
    for site, target in zip(sites, CALL_ORDER, strict=True):
        if platform == "linux" and target == compress.ENTRY:
            if isa == "x86_64":
                expected.append((site + 1, "R_X86_64_PLT32", target + "-0x4"))
                patched[site:site+5] = bytes.fromhex("e800000000")
            else:
                expected.append((site, "R_AARCH64_CALL26", target))
                patched[site:site+4] = bytes.fromhex("00000094")
        elif call_kind:
            symbol = "_" + target if platform == "macos" and target == compress.ENTRY else target
            expected.append((site + (isa == "x86_64"), call_kind, symbol))
            placeholder = bytes.fromhex("e800000000" if isa == "x86_64" else "00000094")
            patched[site:site + len(placeholder)] = placeholder
        else:
            name = ("_" if platform == "macos" and "_" + target in symbols else "") + target
            require(call_target(raw, start, site, isa) == symbols[name], f"{obj}: incorrect resolved call target")
    require(sorted(relocs) == sorted(expected), f"{obj}: unexpected relocations")
    require(patched == raw, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    result = ["namespace Crypto.BlsSign"]
    for isa, prefix in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-adx", "x86Sha"), ("riscv64", "riscv")):
        code, sites, destinations, delta = models[isa]
        result.extend(("", f"def {prefix}CallOffsets : List Nat := {sites}"))
        for name, displacement in zip(("Secret", "Point", "Mul", "Compress"), destinations, strict=True):
            result.append(f"def {prefix}{name}Delta : Int := {displacement}")
        result.append(f"def {prefix}DstDelta : Int := {delta}")
        result.append(f"def {prefix}Instructions : List (Array UInt8) := [")
        result.append(",\n".join("  #[" + ", ".join(f"0x{b:02x}" for b in ins) + "]" for ins in code))
        result.append("]")
    result.append("def riscvReturnFetchSuffix : Array UInt8 := #[" + ", ".join(map(str, RETURN_SUFFIX)) + "]")
    return "\n".join(result + ["", "end Crypto.BlsSign", ""])


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    require(Path(build).resolve() == (root / "build").resolve(), "must bind candidate build")

    def child(module):
        script = root / "tests/runner" / (module.__name__ + ".py")
        command = [sys.executable, "-I", str(script)]
        data = json.loads(subprocess.check_output([*command, "--build", str(build)], text=True, cwd=root))
        if module is multiply:
            data = {target: {**row["children"], "code_sha256": row["scalar_sha256"]} for target, row in data.items()}
            return MUL, data
        return module.ENTRY, data

    parsers = secret.linux_images(build, nm, objdump)
    require((root / secret.IMAGE).read_text() == secret.render(parsers), "scalar parser differs from Lean")
    with ThreadPoolExecutor(max_workers=3) as workers:
        reports = dict(workers.map(child, (point, multiply, compress)))
    expected = {f"{os_name}-{isa}" for isa in SIZES for os_name in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos"))}
    expected |= {key + "-sha" for key in expected if key != "linux-riscv64"}
    for name, report in reports.items():
        require(set(report) == expected, f"{name}: expected all 13 profiles")
    def inspect_isa(isa):
        results, models = {}, {}
        with TemporaryDirectory(prefix="bls-sign-linked-") as scratch:
            for fast_profile in ((False,) if isa == "riscv64" else (False, True)):
                for platform in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
                    target = f"{platform}-{isa}" + ("-sha" if fast_profile else "")
                    folder = Path(build) / f"{platform}-{isa}"
                    member_name = "bls12381x.o" if fast_profile and isa == "x86_64" else "bls12381.o"
                    obj = folder / member_name
                    archive = folder / ("libasm-crypto-sha.a" if fast_profile else "libasm-crypto.a")
                    member, library = obj.read_bytes(), archive.read_bytes()
                    export = ("_" if platform == "macos" else "") + ENTRY
                    require(subprocess.check_output(["llvm-ar", "p", str(archive), member_name]) == member, f"{target}: wrong archive member")
                    index = BINDER.archive_binding(platform, library, member, export.encode(), member_name)
                    probe = Path(scratch) / target
                    relink(isa, platform, archive, probe, export, lld, lld_link, ld64)
                    children = {name: report[target] for name, report in reports.items()}
                    require(all(record["object_sha256"] == BINDER.sha256(member) and
                                record["archive_sha256"] == BINDER.sha256(library)
                                for record in children.values()), f"{target}: child build differs")
                    offset, instructions = parsers[isa]
                    children[secret.ENTRY] = {"code_sha256": BINDER.sha256(b"".join(instructions)),
                                              "modulus_offset": offset}
                    wrapper = inspect(probe, platform, isa, children, nm, objdump)
                    key = isa + ("-adx" if isa == "x86_64" and fast_profile else "")
                    require(models.setdefault(key, wrapper) == wrapper, f"{target}: different BLS signing image")
                    verify_object(obj, platform, isa, wrapper, nm, objdump)
                    code, sites, destinations, delta = wrapper
                    receipt = {"archive_member_entry": index, "archive_sha256": BINDER.sha256(library),
                               "object_sha256": BINDER.sha256(member), "relink_sha256": BINDER.sha256(probe.read_bytes()),
                               "code_sha256": BINDER.sha256(b"".join(code)), "call_sites": sites,
                               "callee_deltas": destinations, "dst_delta": delta, "modulus_offset": offset,
                               "callee_code_sha256": {name: value["code_sha256"] for name, value in children.items()}}
                    if isa == "riscv64":
                        receipt["return_fetch_suffix"] = RETURN_SUFFIX.hex()
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast_profile else "runner") + (".exe" if platform == "windows" else ""))
                        require(inspect(runner, platform, isa, children, nm, objdump) == wrapper, f"{target}: runner differs")
                        require(all(record["runner_sha256"] == BINDER.sha256(runner.read_bytes())
                                    for name, record in children.items() if name != secret.ENTRY), f"{target}: runner identity differs")
                        receipt["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                    results[target] = receipt
        return results, models

    results, models = {}, {}
    with ThreadPoolExecutor(max_workers=3) as workers:
        for records, images in workers.map(inspect_isa, SIZES):
            results.update(records)
            models.update(images)
    require(set(results) == expected, "wrapper profile set differs")
    source = image_source(models)
    if generate is None:
        require((root / IMAGE).read_text() == source, "BLS signing image differs")
    else:
        generate.write_text(source)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

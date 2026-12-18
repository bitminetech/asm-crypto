"""Bind G2 addition, its transitive field calls and the complete caller inventory."""
import argparse
import subprocess
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g2_double_linked_images as double
from check_p256_point_affine_linked_images import literal_address
from check_x25519_add_linked_images import macho_code_at, pe_code_at
from check_arm64_artifacts import require
from check_bls_fp_sub_linked_images import EXPORTED, MEMBER, elf_executable_bytes, relocs_at
from check_bls_fp_inverse_linked_images import BINDER, ROOT, calls, chunks, region, relink

LEAF = "crypto_bls_g2_add"
MODEL = "lean/Models/BlsG2AddImage.lean"
SIZES = {"arm64": 1268, "x86_64": 1883, "riscv64": 720}
CALLERS = {
    "crypto_bls_g2_mul": (2, {"arm64": 576, "x86_64": 1105, "riscv64": 290}),
    "crypto_bls_clear_cofactor": (5, {"arm64": 240, "x86_64": 297, "riscv64": 216}),
    "crypto_bls_hash_to_g2_point": (1, {"arm64": 248, "x86_64": 293, "riscv64": 240}),
    "crypto_bls_aggregate": (1, {"arm64": 308, "x86_64": 456, "riscv64": 298}),
    "crypto_bls_miller_add": (1, {"arm64": 412, "x86_64": 509, "riscv64": 330}),
    "crypto_kzg_verify_impl": (1, {"arm64": 716, "x86_64": 1690, "riscv64": 480}),
}
OPERATIONS = ("add", "sub", "square", "mul")
ORDER = ("square", "square", "mul", "mul", "mul", "mul", "mul", "mul",
         "sub", "add", "square", "mul", "sub", "add", "mul", "square",
         "sub", "sub", "sub", "sub", "mul", "add", "mul", "sub", "add",
         "square", "sub", "sub", "mul", "double")
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
TABLE = ((1 << 384) % P).to_bytes(48, "little")
CALL_ORDER = tuple("crypto_bls_fp2_" + op if op != "double" else double.LEAF for op in ORDER)
LITERALS = {"arm64": (0x3f4, 0x428), "x86_64": (0x5cd, 0x636), "riscv64": (0x224,)}
REGISTER = {"arm64": 11, "x86_64": bytes.fromhex("488d0d"), "riscv64": 14}
SUFFIX = bytes.fromhex("0100")


def caller_region(path, os_name, isa, caller, size, nm):
    if caller != "crypto_bls_aggregate":
        return region(os_name, path, isa, caller, size, nm)
    flags = ["-S", "-n"] if os_name == "linux" else ["-n"]
    symbols = subprocess.check_output([nm, *flags, path], text=True).splitlines()
    exported = ("_" if os_name == "macos" else "") + caller
    rows = [line.split() for line in symbols if line.split()[-1:] == [exported]]
    require(len(rows) == 1 and rows[0][-2] in ("T", "t"), f"{path}: missing {caller}")
    entry = int(rows[0][0], 16)
    if os_name == "linux":
        require(int(rows[0][1], 16) == size, f"{path}: incorrect {caller} size")
        return entry, elf_executable_bytes(path, entry, size)
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return entry, reader(path, isa, entry, size, leaf=caller)


def inspect(path, os_name, isa, checked, nm, objdump):
    entry, raw = region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = chunks(path, entry, raw, isa, objdump)
    targets = {}
    for child, label, widths in double.CHILDREN:
        base, body = region(os_name, path, isa, child.LEAF, widths[isa], nm)
        digest = "wrapper_sha256" if label in ("Add", "Sub") else "code_sha256"
        require(BINDER.sha256(body) == checked[child.LEAF][digest], f"{path}: {child.LEAF} differs")
        targets[label.lower()] = base
    target, body = region(os_name, path, isa, double.LEAF, double.SIZES[isa], nm)
    require(BINDER.sha256(body) == checked["code_sha256"], f"{path}: G2 doubling differs")
    targets["double"] = target
    branches = calls(code, entry, isa)
    require([callee for _, callee in branches] == [targets[name] for name in ORDER],
            f"{path}: unexpected ordered G2 addition callees")
    if isa == "riscv64":
        require(elf_executable_bytes(path, entry + SIZES[isa], 2) == SUFFIX,
                f"{path}: wrong G2 addition return fetch suffix")
    pools = [literal_address(isa, raw, entry, site, REGISTER[isa]) for site in LITERALS[isa]]
    require(len(set(pools)) == 1, f"{path}: inconsistent G2 infinity literals")
    one = pools[0] + (0 if isa == "x86_64" else 56)
    if os_name == "linux":
        one_bytes = elf_executable_bytes(path, one, 48)
    else:
        reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
        one_bytes = reader(path, isa, one, 48, leaf="Montgomery one")
    require(one_bytes == TABLE, f"{path}: Montgomery one differs")
    caller_sites = {}
    for caller, (count, sizes) in CALLERS.items():
        address, body = caller_region(path, os_name, isa, caller, sizes[isa], nm)
        instructions = chunks(path, address, body, isa, objdump)
        sites = {site for site, target in calls(instructions, address, isa) if target == entry}
        require(len(sites) == count, f"{path}: expected {count} calls to {LEAF} in {caller}")
        cursor = 0
        pinned = []
        for i, instruction in enumerate(instructions):
            if cursor in sites:
                setup = instructions[i - 3:i + 1]
                require(len(setup) == 4, f"{path}: incomplete caller ABI setup in {caller}")
                pinned.append((cursor, b"".join(setup).hex()))
            cursor += len(instruction)
        require(len(pinned) == count, f"{path}: caller setup is incomplete in {caller}")
        caller_sites[caller] = pinned
    return code, tuple(site for site, _ in branches), tuple(target - entry for target in targets.values()), one - entry, caller_sites


def image_source(images):
    lines = ["namespace Crypto.BlsG2Add", ""]
    for isa, tag in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86ADX"), ("riscv64", "riscv")):
        code, sites, deltas, one, caller_sites = images[isa]
        lines.append(f"def {tag}Calls : List Nat := {list(sites)}")
        for name, delta in zip(("Add", "Sub", "Square", "Mul", "Double"), deltas):
            lines.append(f"def {tag}{name}Delta : Int := {delta}")
        lines.append(f"def {tag}MontgomeryOneDelta : Int := {one}")
        for caller, pinned in caller_sites.items():
            identifier = "".join(part.title() for part in caller.removeprefix("crypto_").split("_"))
            edges = ", ".join(f'({site}, "{setup}")' for site, setup in pinned)
            lines.append(f"def {tag}{identifier}Calls : List (Nat × String) := [{edges}]")
        if isa == "riscv64":
            lines.append("def riscvReturnFetchSuffix : Array UInt8 := #[0x01, 0x00]")
        lines.append(f"def {tag}Instructions : List (Array UInt8) := [")
        lines.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in item) + "]," for item in code)
        lines.extend(("]", ""))
    return "\n".join(lines + ["end Crypto.BlsG2Add", ""])


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 * len(CALL_ORDER) if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    if isa == "riscv64":
        labels = {fields[2]: int(fields[0], 16)
                  for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                  if len(fields := line.split()) == 3 and fields[2].startswith(".L")}
        source_calls = [site + 4 * i for i, site in enumerate(sites)]
        for offset in LITERALS[isa]:
            source = offset + 4 * sum(site < offset for site in sites)
            hi, = [sym for loc, kind, sym in relocations if loc == source and kind == "R_RISCV_PCREL_HI20"]
            lo, = [sym for loc, kind, sym in relocations if loc == source + 4 and kind == "R_RISCV_PCREL_LO12_I"]
            require(labels[lo] == entry + source and text[labels[hi] + 56:labels[hi] + 104] == TABLE,
                    f"{obj}: literal relocation differs")
            expected_relocs.extend(((source, "R_RISCV_PCREL_HI20", hi), (source, "R_RISCV_RELAX", "*ABS*"),
                                    (source + 4, "R_RISCV_PCREL_LO12_I", lo), (source + 4, "R_RISCV_RELAX", "*ABS*")))
            pair = int.from_bytes(expected[offset:offset + 8], "little") & 0x000fffff00000fff
            expected = expected[:offset] + pair.to_bytes(8, "little") + expected[offset + 8:]
        for source, kind, name in relocations:
            if kind not in ("R_RISCV_BRANCH", "R_RISCV_RVC_BRANCH", "R_RISCV_RVC_JUMP"):
                continue
            offset = source - 4 * sum(site < source for site in source_calls)
            if kind == "R_RISCV_RVC_BRANCH":
                target, width, mask = double.compressed_branch_target(expected, offset)
            else:
                target, width, mask = double.rv_local_target(expected, offset, kind)
            original = target + 4 * sum(site < target for site in sites)
            require(0 <= target < len(expected) and labels.get(name) == entry + original,
                    f"{obj}: incorrect G2 local target")
            word = int.from_bytes(expected[offset:offset + width], "little")
            expected = expected[:offset] + (word & ~mask).to_bytes(width, "little") + expected[offset + width:]
            expected_relocs.append((source, kind, name))
    if os_name == "macos" and isa == "x86_64":
        anchor = "crypto_kzg_recover_cells_and_kzg_proofs"
        table_base, = [int(row[0], 16) for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                       if len(row := line.split()) == 3 and row[1:] == ["T", "_" + anchor]]
        for site in LITERALS[isa]:
            start = site + 3
            expected_relocs.append((start, "X86_64_RELOC_SIGNED", "_" + anchor))
            addend = raw[start:start + 4]
            loc = table_base + int.from_bytes(addend, "little", signed=True)
            require(loc >= 0 and text[loc:loc + len(TABLE)] == TABLE, f"{obj}: table relocation differs")
            expected = expected[:start] + addend + expected[start + 4:]
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name in ("macos", "windows"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected call relocation")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld",
          lld_link="lld-link", ld64="ld64.lld", generate=None):
    reports = double.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    require(len(reports) == 13, "G2 addition requires thirteen checked doubling profiles")

    def inspect_isa(isa):
        # Use an independent member inventory per ISA. SHA profiles replace
        # sha256.o, and the x86 ADX profile also replaces bls12381.o.
        spec = importlib.util.spec_from_file_location("archive_inventory",
                                                      Path(__file__).with_name("check_arm64_artifacts.py"))
        inventory = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(inventory)
        baseline = inventory.CORE_OBJECTS
        results, wrappers = {}, {}
        with TemporaryDirectory(prefix="bls-g2-add-linked-") as scratch:
            for target in reports:
                normal = target.removesuffix("-sha")
                os_name, arch = normal.split("-", 1)
                if arch != isa:
                    continue
                suffix = target[len(normal):]
                adx = bool(suffix) and isa == "x86_64"
                key = "x86_64-sha" if adx else isa
                member_name = "bls12381x.o" if adx else MEMBER
                folder = build / normal
                obj, archive = folder / member_name, folder / f"libasm-crypto{suffix}.a"
                member, raw_archive = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + EXPORTED
                inventory.CORE_OBJECTS = tuple(
                    member_name if name == "bls12381.o" else
                    "sha256x.o" if suffix and name == "sha256.o" else name for name in baseline)
                require(inventory.archive_object(raw_archive, member_name) == member,
                        f"{target}: archive member differs from the object")
                index = BINDER.archive_binding(os_name, raw_archive, member, export.encode(), member_name)
                probe = Path(scratch) / target
                relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                children = reports[target]
                require(children["archive_sha256"] == BINDER.sha256(raw_archive)
                        and children["object_sha256"] == BINDER.sha256(member), f"{target}: doubling object differs")
                wrapper = inspect(probe, os_name, isa, children, nm, objdump)
                require(wrappers.setdefault(key, wrapper) == wrapper, f"{target}: different linked wrapper")
                code, sites, deltas, pool, parents = wrapper
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                result = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(raw_archive),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "one_delta": pool, "one_sha256": BINDER.sha256(TABLE),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites, "callee_deltas": deltas,
                    "caller_sites": parents, "return_fetch_suffix": SUFFIX.hex() if isa == "riscv64" else "",
                    double.LEAF: children,
                }
                if os_name != "macos":
                    runner = folder / ("runner" + suffix + (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, children, nm, objdump) == wrapper,
                            f"{target}: runner differs from relink")
                    result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                results[target] = result
        return results, wrappers

    results, wrappers = {}, {}
    with ThreadPoolExecutor(max_workers=3) as pool:
        for entries, models in pool.map(inspect_isa, SIZES):
            results.update(entries)
            wrappers.update(models)
    require(len(results) == 13 and len(wrappers) == 4, "missing G2 addition profiles")
    source = image_source(wrappers)
    if generate is not None:
        generate.write_text(source)
    else:
        require((root / MODEL).read_text() == source, "G2 addition model differs from checked targets")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", ROOT, generate=args.generate), indent=2, sort_keys=True))

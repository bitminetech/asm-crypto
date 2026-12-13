"""Bind the linked Fp2 square and its Fp addition, subtraction and Montgomery multiplication."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_mul_standard_images as mul
import check_bls_fp_sub_standard_linked_images as sub
import check_bls_fp6_neg_linked_images as linked
from check_arm64_artifacts import require
from check_bls_fp2_mul_nr_standard_linked_images import call_target

BINDER = linked.BINDER
LEAF = "crypto_bls_fp2_square"
MODEL = "lean/Models/BlsFp2SquareStandardImage.lean"
SIZES = {"arm64": 0x98, "x86_64": 0x82, "riscv64": 0x78}
CALLEES = (add, sub, mul)
CALL_ORDER = (add, sub, mul, mul, add)
# Exact argument setup and linked call sites in each production caller.
CALLERS = {'x86_64': {'fp6_inverse': (528,
                            [(30, '4889ef488d3424'),
                             (113, '488dbdc0000000488d742460'),
                             (188, '488d7d60488db424c0000000')]),
            'g2_add': (1883,
                       [(37, '488dbbc0000000488d3424'),
                        (54, '488dbdc0000000488d742460'),
                        (746, '488dbc2400030000488db42440020000'),
                        (883, '488dbc24e0010000488db42400030000'),
                        (1163, '488dbc24a0020000488db42440020000')]),
            'g2_affine': (199, [(48, '488d3c24488d742460')]),
            'g2_double': (1700,
                          [(35, '488d7d00488db42420010000'),
                           (52, '488d7d60488db424c0000000'),
                           (69, '488dbc24c0000000488d3424'),
                           (109, '488d7c2460488db424c0000000'),
                           (262, '488dbc2420010000488d742460')]),
            'g2_in_subgroup': (1272,
                               [(389, '488dbc24c0000000488db42420010000'),
                                (410, '488dbc24a0020000488db42480010000')]),
            'g2_uncompress': (1498, [(690, '488d3c24488db424c0000000')]),
            'iso_map_g2': (1355, [(38, '488d7d00488d3424')]),
            'miller_add': (795, [(43, '488dbdc0000000498db620010000')]),
            'miller_double': (961,
                              [(34, '488d7d00498d7500'),
                               (50, '488dbdc0000000498d7560'),
                               (66, '488d7d60498db520010000'),
                               (436, '498dbd20010000498db580010000'),
                               (478, '498dbd40020000498db5e0010000'),
                               (569, '498dbdc0000000498d7500')]),
            'simple_swu': (1205, [(38, '488d7d00488d3424'), (78, '488d7c2460488db424c0000000')]),
            'swu_g': (119, [(35, '488d7d00488d3424')])},
 'arm64': {'fp6_inverse': (396,
                           [(48, '80020091e1030091'),
                            (104, '80020391e1830191'),
                            (160, '80820191e1030391')]),
           'g2_add': (1268,
                      [(52, '60020391e1030091'),
                       (64, '80020391e1830191'),
                       (532, 'e0030c91e1030991'),
                       (608, 'e0830791e1030c91'),
                       (764, 'e0830a91e1030991')]),
           'g2_affine': (260, [(60, 'e0030091e1830191')]),
           'g2_double': (812,
                         [(32, '80020091e1830491'),
                          (44, '80820191e1030391'),
                          (56, 'e0030391e1030091'),
                          (84, 'e0830191e1030391'),
                          (176, 'e0830491e1830191')]),
           'g2_in_subgroup': (860, [(288, 'e0030391e1830491'), (300, 'e0830a91e1030691')]),
           'g2_uncompress': (788, [(416, 'e0030091e1030391')]),
           'iso_map_g2': (892, [(52, '80020091e1030091')]),
           'miller_add': (448, [(56, '80020391e1820491')]),
           'miller_double': (668,
                             [(52, '80020091c1020091'),
                              (64, '80020391c1820191'),
                              (76, '80820191c1820491'),
                              (364, 'c0820491c1020691'),
                              (392, 'c0020991c1820791'),
                              (452, 'c0020391c1020091')]),
           'simple_swu': (684, [(52, '80020091e1030091'), (80, 'e0830191e1030391')]),
           'swu_g': (152, [(52, '80020091e1030091')])},
 'riscv64': {'fp6_inverse': (326, [(54, '4a858a85'), (96, '1305090c8c10'), (136, '130509068c01')]),
             'g2_add': (720,
                        [(68, '1385040c8a85'),
                         (78, '1305090c8c10'),
                         (266, '08068c04'),
                         (314, '88130c06'),
                         (416, '08158c04')]),
             'g2_affine': (164, [(46, '0a858c10')]),
             'g2_double': (466,
                           [(16, '4a850c12'),
                            (26, '130509068c01'),
                            (34, '88018a85'),
                            (52, '88108c01'),
                            (110, '08128c10')]),
             'g2_in_subgroup': (554, [(146, '88010c12'), (154, '08150c03')]),
             'g2_uncompress': (560, [(342, '0a858c01')]),
             'iso_map_g2': (696, [(72, '4a858a85')]),
             'miller_add': (342, [(46, '1305090c93850a12')]),
             'miller_double': (542,
                               [(40, '4a85d285'),
                                (52, '1305090c93050a06'),
                                (64, '1305090693050a12'),
                                (276, '13050a1293050a18'),
                                (302, '13050a2493050a1e'),
                                (358, '13050a0cd285')]),
             'simple_swu': (490, [(72, '4a858a85'), (92, '88108c01')]),
             'swu_g': (120, [(44, '4a858a85')])}}


def calls(code, entry, isa):
    if isa != "arm64":
        return linked.calls(code, entry, isa)
    result = []
    for i, instruction in enumerate(code):
        word = int.from_bytes(instruction, "little")
        if word >> 26 == 0x25:
            site = 4 * i
            result.append((site, entry + site + 4 * sub.signed(word & 0x3FFFFFF, 26)))
    return result


def inspect(path, os_name, isa, nm, objdump, accelerated):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = sub.chunks(path, entry, raw, isa, objdump)
    targets = {}
    for binder in CALLEES:
        layout = mul.ACCELERATED_LAYOUT if binder is mul and accelerated else binder.LAYOUT
        address, _ = linked.region(os_name, path, isa, binder.LEAF, layout[isa][1], nm)
        targets[binder] = address
    branches = calls(code, entry, isa)
    require([target for _, target in branches] == [targets[child] for child in CALL_ORDER],
            f"{path}: unexpected ordered scalar callees")
    if isa == "riscv64":
        require(sub.elf_executable_bytes(path, entry + SIZES[isa], 2) == b"\x13\x00",
                f"{path}: unexpected return fetch suffix")
    return code, [site for site, _ in branches], [targets[child] - entry for child in CALLEES]


def inspect_callers(path, os_name, isa, nm, objdump):
    target, _ = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    reports = {}
    for name, (size, expected) in CALLERS[isa].items():
        name = "crypto_bls_" + name
        entry, raw = linked.region(os_name, path, isa, name, size, nm)
        code = sub.chunks(path, entry, raw, isa, objdump)
        offset = 0
        calls = []
        for index, insn in enumerate(code):
            if call_target(insn, entry + offset, isa) == target:
                require(index >= 2, f"{path}: missing Fp2 square arguments in {name}")
                calls.append((offset, b"".join(code[index - 2:index]).hex()))
            offset += len(insn)
        require(calls == expected, f"{path}: {name} Fp2 square call sites or argument setup differ")
        reports[name] = {"call_sites": [site for site, _ in calls], "caller_sha256": BINDER.sha256(raw)}
    return reports


def object_provenance(obj, os_name, isa, code, sites, nm, objdump):
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    original_size = SIZES[isa] + (4 * len(CALL_ORDER) if isa == "riscv64" else 0)
    raw = bytes(BINDER.object_text(objdump, obj, section))[entry:entry + original_size]
    require(len(raw) == original_size, f"{obj}: short wrapper object")
    relocations = sub.relocs_at(obj, entry, original_size, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALL_ORDER)))):
        if isa == "arm64" and os_name == "windows":
            expected_relocs.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name in ("macos", "windows") and relocations:
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
        elif isa == "riscv64":
            loc = site + 4 * i
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee.LEAF), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
    require(sorted(relocations) == sorted(expected_relocs), f"{obj}: unexpected call relocation")
    require(raw == expected, f"{obj}: object differs outside approved relocation bytes")


def image_source(models):
    source = ["namespace Crypto.BlsFp2SquareStandard.Image"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("x86_64-sha", "x86Sha"), ("riscv64", "riscv")):
        code, sites, deltas = models[isa]
        source.extend(["", f"def {name}CallOffsets : List Nat := {sites}",
                       f"def {name}AddDelta : Int := {deltas[0]}",
                       f"def {name}SubDelta : Int := {deltas[1]}",
                       f"def {name}MulDelta : Int := {deltas[2]}",
                       f"def {name}Instructions : List (Array UInt8) := ["])
        source.extend("  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "],"
                      for instruction in code[:-1])
        source.extend(("  #[" + ", ".join(f"0x{byte:02x}" for byte in code[-1]) + "]", "]"))
    return "\n".join(source + ["", "def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]", "", "end Crypto.BlsFp2SquareStandard.Image", ""])


def verify_profiles(build, nm, objdump, lld, lld_link, ld64, root):
    all_models = {}
    report = {}
    multiplication = mul.check(build, nm, root)
    with TemporaryDirectory() as scratch:
        for accelerated in (False, True):
            receipts = [callee.verify(build, nm, objdump, lld, lld_link, ld64,
                                      accelerated=accelerated)[0] for callee in (add, sub)]
            for target in receipts[0]:
                os_name, isa = target.split("-", 1)
                name = target + ("-sha" if accelerated else "")
                directory = build / target
                member_name = "bls12381x.o" if accelerated and isa == "x86_64" else "bls12381.o"
                obj = directory / member_name
                archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                member, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + sub.EXPORTED
                index = BINDER.archive_binding(os_name, archive_bytes, member, export.encode(), member_name)
                probe = Path(scratch) / name
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                code, sites, deltas = inspect(probe, os_name, isa, nm, objdump, accelerated)
                key = isa + ("-sha" if accelerated and isa == "x86_64" else "")
                require(all_models.setdefault(key, (code, sites, deltas)) == (code, sites, deltas),
                        f"{name}: different linked wrapper")
                object_provenance(obj, os_name, isa, code, sites, nm, objdump)
                callers = inspect_callers(probe, os_name, isa, nm, objdump)
                runner_digest = {}
                if os_name != "macos":
                    runner = directory / ("runner" + ("-sha" if accelerated else "") +
                                          (".exe" if os_name == "windows" else ""))
                    require(inspect(runner, os_name, isa, nm, objdump, accelerated) == (code, sites, deltas),
                            f"{name}: runner differs")
                    require(inspect_callers(runner, os_name, isa, nm, objdump) == callers,
                            f"{name}: production calls differ from the relinked probe")
                    runner_digest = {"runner_sha256": BINDER.sha256(runner.read_bytes())}
                report[name] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(member),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(code)),
                    "call_sites": sites,
                    "callers": callers,
                    "callee_deltas": deltas,
                    "fp_add": receipts[0][target],
                    "fp_sub": receipts[1][target],
                    "fp_mul": multiplication[name],
                    **runner_digest,
                }
    return report, all_models


def verify(build, nm, objdump, lld, lld_link, ld64, root=ROOT):
    # The scalar add and subtract binders switch the shared archive parser to
    # each profile's member set. Restore the caller's set on every exit.
    saved_members = add.artifacts.CORE_OBJECTS
    saved_mul_members = mul.binder.CORE_OBJECTS
    baseline_members = tuple(
        {"sha256x.o": "sha256.o", "bls12381x.o": "bls12381.o"}.get(member, member)
        for member in saved_members
    )
    add.artifacts.CORE_OBJECTS = baseline_members
    mul.binder.CORE_OBJECTS = baseline_members
    try:
        return verify_profiles(build, nm, objdump, lld, lld_link, ld64, root)
    finally:
        add.artifacts.CORE_OBJECTS = saved_members
        mul.binder.CORE_OBJECTS = saved_mul_members


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld"):
    report, models = verify(build, nm, objdump, lld, lld_link, ld64, root)
    require((root / MODEL).read_text() == image_source(models), "Fp2 square linked model differs")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        report, model = verify(args.build, "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
        args.generate.write_text(image_source(model))
    else:
        report = check(args.build, "llvm-nm", ROOT)
    print(json.dumps(report, indent=2, sort_keys=True))

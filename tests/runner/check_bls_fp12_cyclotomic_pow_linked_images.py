"""Bind cyclotomic exponentiation, the Montgomery one, and its two linked callees."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_fp12_cyclotomic_square_linked_images as square
import check_bls_fp12_mul_linked_images as multiply
import check_bls_fp6_neg_linked_images as linked
import check_bls_fp_sub_linked_images as scalar
from check_arm64_artifacts import require
from check_kzg_bit_reversal_linked_images import RELOC_FIELDS

BINDER = linked.BINDER
LEAF = "crypto_bls_fp12_cyclotomic_pow"
MODEL = "lean/Models/BlsFp12CyclotomicPowImage.lean"
SIZES = {"arm64": 0x274, "x86_64": 0x678, "riscv64": 0xEE}
CALLEES = (square, multiply)
MODULUS = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
ONE = ((1 << 384) % MODULUS).to_bytes(48, "little")


def table_address(code, entry, isa):
    """The zero-exponent path loads the first six Fp limbs from this record."""
    raw = b"".join(code)
    if isa == "arm64":
        site = 0x2C
        adr, add = struct.unpack_from("<II", raw, site)
        require(adr & 0x9F00001F == 0x1000000B and add == 0x9100E16B, "unexpected ARM one lookup")
        offset = scalar.signed(((adr >> 5) & 0x7FFFF) * 4 + ((adr >> 29) & 3), 21)
        return site, entry + site + offset + 56
    if isa == "x86_64":
        site = 0x20
        require(raw[site:site + 3] == bytes.fromhex("488d0d"), "unexpected x86 one lookup")
        relative, = struct.unpack_from("<i", raw, site + 3)
        return site, entry + site + 7 + relative
    site = 0x28
    upper, lower, field = struct.unpack_from("<III", raw, site)
    require(upper & 0xFFF == 0xE97 and lower & 0xFFFFF == 0xE8E93 and field == 0x038E8E93,
            "unexpected RV64 one lookup")
    relative = scalar.signed(upper >> 12, 20) * 4096 + scalar.signed(lower >> 20, 12)
    return site, entry + site + relative + 56


def table_bytes(path, os_name, isa, address):
    if os_name == "linux":
        return scalar.elf_executable_bytes(path, address, len(ONE))
    reader = BINDER.macho_code_at if os_name == "macos" else BINDER.pe_code_at
    return reader(path, isa, address, len(ONE), leaf=f"{LEAF} Montgomery one")


def inspect(path, os_name, isa, parents, nm, objdump):
    entry, raw = linked.region(os_name, path, isa, LEAF, SIZES[isa], nm)
    code = scalar.chunks(path, entry, raw, isa, objdump)
    one_at, one = table_address(code, entry, isa)
    require(table_bytes(path, os_name, isa, one) == ONE, f"{path}: incorrect Montgomery one")
    targets = []
    for callee, model in zip(CALLEES, parents):
        address, data = linked.region(os_name, path, isa, callee.LEAF, callee.SIZES[isa], nm)
        require(data == b"".join(model[isa][0]), f"{path}: linked {callee.LEAF} differs")
        targets.append(address)
    branches = square.calls(code, entry, isa)
    require([address for _, address in branches] == targets, f"{path}: wrong square/multiply calls")
    if isa == "riscv64":
        for start, length in zip([entry, *targets], [SIZES[isa], *(callee.SIZES[isa] for callee in CALLEES)]):
            scalar.elf_executable_bytes(path, start + length, 2)
    return code, tuple(site for site, _ in branches), tuple(address - entry for address in targets), one_at, one - entry


def riscv_relocations(obj, nm, text, code, sites, one_at, entry, entries):
    symbols = {}
    for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3:
            try:
                symbols[fields[2]] = int(fields[0], 16)
            except ValueError:
                pass

    def unrelaxed(off):
        return off + 4 * sum(call < off for call in sites)

    def target_relocation(offset, style, target):
        options = [(off, kind, name) for off, kind, name in entries if off == offset and kind == style]
        require(len(options) == 1 and symbols.get(options[0][2]) == target,
                f"{obj}: wrong {style} relocation target at {offset:#x}: {options!r}, expected {target:#x}, got {[symbols.get(name) for _, _, name in options]}")
        return options[0]

    branch_kinds = {}
    relocations = []
    pc = 0
    rewritten = []
    for instruction in code:
        word = int.from_bytes(instruction, "little")
        kind = None
        if len(instruction) == 4 and word & 0x7F == 0x63:
            kind = "R_RISCV_BRANCH"
        elif len(instruction) == 2 and word & 0xE003 == 0xA001:
            kind = "R_RISCV_RVC_JUMP"
        elif len(instruction) == 2 and word & 0xE003 in (0xC001, 0xE001):
            kind = "R_RISCV_RVC_BRANCH"
        if kind is not None and pc not in (0x46, 0x5A, 0x92):
            _, width, fields = RELOC_FIELDS[kind]
            displacement = 0
            for source, destination, count in fields:
                mask = (1 << count) - 1
                displacement |= ((word >> destination) & mask) << source
                word &= ~(mask << destination)
            target = pc + scalar.signed(displacement, width)
            relocations.append(target_relocation(unrelaxed(pc), kind, entry + unrelaxed(target)))
            branch_kinds[pc] = kind
        rewritten.append(word.to_bytes(len(instruction), "little"))
        pc += len(instruction)
    require(set(branch_kinds) == {0x24, 0x9E, 0xA4, 0xA8, 0xBC, 0xCC},
            f"{obj}: wrong cyclotomic-pow branch offsets")

    high = [name for off, kind, name in entries if off == one_at and kind == "R_RISCV_PCREL_HI20"]
    require(len(high) == 1 and high[0] in symbols, f"{obj}: missing Montgomery-one relocation")
    one = symbols[high[0]] + 56
    require(text[one:one + len(ONE)] == ONE, f"{obj}: incorrect relocated Montgomery one")
    relocations.extend((
        target_relocation(one_at, "R_RISCV_PCREL_HI20", one - 56),
        target_relocation(one_at + 4, "R_RISCV_PCREL_LO12_I", entry + one_at),
        (one_at, "R_RISCV_RELAX", "*ABS*"),
        (one_at + 4, "R_RISCV_RELAX", "*ABS*"),
    ))
    code = bytearray(b"".join(rewritten))
    for offset, mask in ((one_at, 0xFFF), (one_at + 4, 0xFFFFF)):
        word, = struct.unpack_from("<I", code, offset)
        struct.pack_into("<I", code, offset, word & mask)
    return bytes(code), relocations


def object_provenance(obj, os_name, isa, model, nm, objdump):
    code, sites, _, one_at, _ = model
    section = "__text" if os_name == "macos" else ".text"
    entry, _ = BINDER.symbol(obj, nm, leaf=LEAF)
    width = SIZES[isa] + (8 if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    actual = text[entry:entry + width]
    expected = b"".join(code)
    entries = scalar.relocs_at(obj, entry, width, section, objdump)
    required = []
    if isa != "riscv64" and not (isa == "x86_64" and os_name == "macos"):
        _, one = table_address([actual], entry, isa)
        require(text[one:one + len(ONE)] == ONE, f"{obj}: incorrect object Montgomery one")
    if isa == "riscv64":
        expected, required = riscv_relocations(obj, nm, text, code, sites, one_at, entry, entries)
    for i, (site, callee) in reversed(tuple(enumerate(zip(sites, CALLEES)))):
        if isa == "riscv64":
            unrelaxed = site + 4 * i
            required.extend(((unrelaxed, "R_RISCV_CALL_PLT", callee.LEAF), (unrelaxed, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:site] + bytes.fromhex("97000000e7800000") + expected[site + 4:]
        elif isa == "arm64" and os_name == "windows":
            required.append((site, "IMAGE_REL_ARM64_BRANCH26", callee.LEAF))
            expected = expected[:site] + bytes.fromhex("00000094") + expected[site + 4:]
        elif isa == "x86_64" and os_name != "linux":
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            required.append((site + 1, kind, callee.LEAF))
            expected = expected[:site + 1] + bytes(4) + expected[site + 5:]
    if isa == "x86_64" and os_name == "macos":
        required.append((one_at + 3, "X86_64_RELOC_SIGNED", "_crypto_kzg_recover_cells_and_kzg_proofs"))
        expected = expected[:one_at + 3] + bytes(4) + expected[one_at + 7:]
        actual = actual[:one_at + 3] + bytes(4) + actual[one_at + 7:]
    require(sorted(entries) == sorted(required), f"{obj}: unexpected relocations {entries!r}")
    require(actual == expected, f"{obj}: bytes differ outside checked relocations")


def image_source(models):
    out = ["namespace Crypto.BlsFp12CyclotomicPow"]
    for isa, name in (("arm64", "arm64"), ("x86_64", "x86"), ("riscv64", "riscv")):
        code, sites, calls, one_at, one_delta = models[isa]
        out.extend(("", f"def {name}SquareOffset : Nat := {sites[0]}",
                    f"def {name}MultiplyOffset : Nat := {sites[1]}",
                    f"def {name}SquareDelta : Int := {calls[0]}",
                    f"def {name}MultiplyDelta : Int := {calls[1]}",
                    f"def {name}OneOffset : Nat := {one_at}",
                    f"def {name}OneDelta : Int := {one_delta}",
                    f"def {name}Instructions : List (Array UInt8) := ["))
        for i, chunk in enumerate(code):
            suffix = "," if i + 1 < len(code) else ""
            out.append("  #[" + ", ".join(f"0x{byte:02x}" for byte in chunk) + "]" + suffix)
        out.append("]")
    limbs = ", ".join(f"0x{word:016x}" for word in struct.unpack("<6Q", ONE))
    out.extend(("", f"def montgomeryOneWords : List (BitVec 64) := [{limbs}]", "", "end Crypto.BlsFp12CyclotomicPow", ""))
    return "\n".join(out)


def check(build, nm, root, *, objdump="llvm-objdump", lld="ld.lld", lld_link="lld-link", ld64="ld64.lld", generate=None):
    bindings = [callee.verify(build, nm, objdump, lld, lld_link, ld64) for callee in CALLEES]
    parents = [binding[1] for binding in bindings]
    for callee, model in zip(CALLEES, parents):
        require((root / callee.MODEL).read_text() == callee.image_source(model), f"{callee.LEAF} model differs")
    models, report = {}, {}
    with TemporaryDirectory() as scratch:
        for isa in SIZES:
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                target = f"{os_name}-{isa}"
                directory = build / target
                obj = directory / scalar.MEMBER
                archive = directory / "libasm-crypto.a"
                object_bytes, archive_bytes = obj.read_bytes(), archive.read_bytes()
                export = ("_" if os_name == "macos" else "") + scalar.EXPORTED
                require(BINDER.archive_object(archive_bytes, scalar.MEMBER) == object_bytes, f"{target}: archive mismatch")
                index = BINDER.archive_binding(os_name, archive_bytes, object_bytes, export.encode(), scalar.MEMBER)
                probe = Path(scratch) / target
                linked.relink(isa, os_name, archive, probe, export, lld, lld_link, ld64)
                model = inspect(probe, os_name, isa, parents, nm, objdump)
                require(models.setdefault(isa, model) == model, f"{target}: relinked model differs")
                object_provenance(obj, os_name, isa, model, nm, objdump)
                record = {}
                if os_name != "macos":
                    runner = directory / ("runner.exe" if os_name == "windows" else "runner")
                    require(inspect(runner, os_name, isa, parents, nm, objdump) == model,
                            f"{target}: runner artifact differs")
                    record["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                report[target] = {
                    "archive_member_entry": index,
                    "archive_sha256": BINDER.sha256(archive_bytes),
                    "object_sha256": BINDER.sha256(object_bytes),
                    "relink_sha256": BINDER.sha256(probe.read_bytes()),
                    "code_sha256": BINDER.sha256(b"".join(model[0])),
                    "call_sites": model[1],
                    "callee_deltas": model[2],
                    "one_offset": model[3],
                    "one_delta": model[4],
                    "one_sha256": BINDER.sha256(ONE),
                    "callees": {callee.LEAF: binding[0][target] for callee, binding in zip(CALLEES, bindings)},
                    **record,
                }
    if generate:
        generate.write_text(image_source(models))
    else:
        require((root / MODEL).read_text() == image_source(models), "Fp12 cyclotomic pow model differs")
        for callee in CALLEES:
            callee.check(build, nm, root, objdump=objdump, lld=lld, lld_link=lld_link, ld64=ld64)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    print(json.dumps(check(args.build, "llvm-nm", args.root, generate=args.generate), indent=2, sort_keys=True))

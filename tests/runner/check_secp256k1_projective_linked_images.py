#!/usr/bin/env python3
"""Bind secp256k1 homogeneous scalar multiplication, doubling and addition to their field operations, constants and callers."""
import argparse
import json
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import archive_object, require
from check_bls_fp2_mul_nr_linked_images import calls
from check_bls_fp6_neg_linked_images import BINDER, region, relink
from check_bls_fp_sub_linked_images import chunks, elf_executable_bytes, relocs_at
from check_modular_add_linked_images import TARGETS, source_bytes
from check_x86_sha256_artifacts import archive_binding
from check_x25519_invert_linked_images import decode_call

from check_p256_point_affine_linked_images import literal_address
from check_p256_public_key_linked_images import public_entry
from check_x25519_add_linked_images import macho_code_at, pe_code_at

ROOT = Path(__file__).resolve().parents[2]

PUBLIC = "crypto_secp256k1_public_key"
PUBLIC_SITES = {
    "arm64": ((80, 128, 180), (17, 17, 17), 112, 296, 0x1b50),
    "x86_64": ((65, 137, 215), (bytes.fromhex("488d15"),) * 3, 112, 395, 0x24a8),
    "riscv64": ((344, 436, 492), (30, 6, 6), 424, 822, 0x2d28),
}


def entry_symbol(op):
    if op == "ecdh":
        return "crypto_secp256k1_ecdh"
    if op == "decompress":
        return "crypto_secp256k1_decompress"
    if op == "lift_x":
        return "crypto_secp256k1_lift_x"
    return PUBLIC if op == "public_key" else "crypto_secp256k1_point_" + op


SIZES = {
    "ecdh": {"arm64": 268, "x86_64": 317, "riscv64": 778},
    "decompress": {"arm64": 180, "x86_64": 211, "riscv64": 612},
    "lift_x": {"arm64": 476, "x86_64": 581, "riscv64": 712},
    "public_key": {"arm64": 328, "x86_64": 413, "riscv64": 852},
    "mul": {"arm64": 364, "x86_64": 504, "riscv64": 344},
    "double": {"arm64": 580, "x86_64": 808, "riscv64": 436},
    "add": {"arm64": 952, "x86_64": 1402, "riscv64": 712},
}


LIFT_LITERALS = {
    "arm64": ((40, 196, 216), (28, 1, 1)),
    "x86_64": ((23, 203, 228), (bytes.fromhex("4c8d3d"), bytes.fromhex("488d35"), bytes.fromhex("488d35"))),
    "riscv64": ((32, 474, 492), (27, 11, 11)),
}


ECDH_SITES = {
    "arm64": (100, 56, 132, 236),
    "x86_64": (90, 42, 137, 299),
    "riscv64": (358, 42, 438, 748),
}


def literal_sites(op, isa):
    if op == "ecdh":
        return ECDH_SITES[isa][:1]
    if op == "decompress":
        return ()
    if op == "lift_x":
        return LIFT_LITERALS[isa][0]
    if op == "public_key":
        return PUBLIC_SITES[isa][0]
    if op == "mul":
        return ({"arm64": 40, "x86_64": 23, "riscv64": 32}[isa],)
    if isa == "riscv64":
        return (42, 50) if op == "add" else (30, 38)
    return (36, 40) if isa == "arm64" else (20, 27)


REGS = {"arm64": (28, 27), "x86_64": (bytes.fromhex("4c8d3d"), bytes.fromhex("4c8d35")), "riscv64": (27, 26)}
OPERATIONS = {"ecdh": "LMF", "decompress": "LF", "lift_x": "MMMAPMMS", "public_key": "MF", "mul": "DA", "double": "MAAAMMMMAMAASMAMMA", "add": "MMMAAMASAAMASAAMASAAMASMMMSMMAMMA"}
LEAVES = tuple("crypto_secp256k1_mod_" + op for op in ("mul", "add", "sub"))
IMAGES = ("Ed25519ScalarMul", "Ed25519ScalarAdd", "Secp256k1ModSub")
# Offsets from each callee to its caller's argument setup followed by a direct call.
SITES = {
    "ecdh": {isa: () for isa in TARGETS},
    "decompress": {isa: () for isa in TARGETS},
    "lift_x": {
        "arm64": ((-2728, "e1030091e00313aa"), (-2532, "e1830091e00315aa"), (-748, "e1030091e00313aa")),
        "x86_64": ((-3993, "4889e64889df"), (-3766, "488d7424204c89e7"), (-1100, "488d34244c89e7")),
        "riscv64": ((-6464, "8a852685"), (-5838, "0c104e85"), (-1800, "8a852685")),
    },
    "public_key": {isa: () for isa in TARGETS},
    "mul": {
        "arm64": (
            (-3376, "e2030291e1030091e0830091"),
            (-2908, "e2030291e1030091e0830091"),
            (-1904, "e2a30991e1a30791e0230891"),
            (-680, "e2030391e1830a91e0830191"),
            (-664, "e2830491e1030b91e0030091"),
        ),
        "x86_64": (
            (-4766, "488d942480000000488d3424488d7c2420"),
            (-4222, "488d942480000000488d3424488d7c2420"),
            (-2681, "488d942468020000488db424e8010000488dbc2408020000"),
            (-842, "488d9424c0000000488db424a0020000488d7c2460"),
            (-816, "488d942420010000488db424c0020000488d3c24"),
        ),
        "riscv64": (
            (-7556, "10018a850810"),
            (-6142, "10018a850810"),
            (-3792, "b014ac132804"),
            (-1012, "90010c158810"),
            (-1002, "10128c050a85"),
        ),
    },
    "double": {
        "arm64": ((-1168, "e0030091e1830191"),),
        "x86_64": ((-1634, "488d3c24488d742460"),),
        "riscv64": ((-916, "0a858c10"),),
    },
    "add": {
        "arm64": ((-1016, "e0030391e1830491e2030691"), (-196, "e0830191e1030391e2030091")),
        "x86_64": ((-1303, "488dbc24c0000000488db42420010000488d942480010000"), (-212, "488d7c2460488d7760488d1424")),
        "riscv64": ((-1344, "88010c121003"), (-188, "88108c010a86")),
    },
}
P = 2**256 - 2**32 - 977
TABLES = (P.to_bytes(32, "little") + (-pow(P, -1, 2**64) % 2**64).to_bytes(8, "little")
          + (2**256 % P).to_bytes(32, "little") + (2**512 % P).to_bytes(32, "little"),
          (21 * 2**256 % P).to_bytes(32, "little"))


LIFT_CHILDREN = (*LEAVES, "crypto_secp256k1_mod_pow")


def children_of(op):
    if op == "ecdh":
        return ("crypto_secp256k1_lift_x", "crypto_secp256k1_point_mul", "crypto_secp256k1_point_affine")
    if op == "decompress":
        return ("crypto_secp256k1_lift_x", "crypto_secp256k1_point_affine")
    if op == "lift_x":
        return tuple(LIFT_CHILDREN["MASP".index(c)] for c in OPERATIONS[op])
    if op == "public_key":
        return ("crypto_secp256k1_point_mul", "crypto_secp256k1_point_affine")
    if op == "mul":
        return ("crypto_secp256k1_point_double", "crypto_secp256k1_point_add")
    return tuple(LEAVES["MAS".index(c)] for c in OPERATIONS[op])


def tables_for(op):
    if op == "ecdh":
        return tables_for("public_key")[:1]
    if op == "decompress":
        return ()
    if op == "lift_x":
        return TABLES[0], ((7 << 256) % P).to_bytes(32, "little"), ((P + 1) // 4).to_bytes(32, "little")
    if op == "public_key":
        order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
        gx = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
        gy = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
        generator = b"".join(((x << 256) % P).to_bytes(32, "little") for x in (gx, gy))
        return order.to_bytes(32, "little"), generator, TABLES[0]
    return TABLES[:1] if op == "mul" else TABLES


def caller_sites(binary, os_name, isa, entry, op):
    size = -SITES[op][isa][0][0]
    if os_name == "linux":
        prefix = elf_executable_bytes(binary, entry - size, size)
    else:
        extract = pe_code_at if os_name == "windows" else macho_code_at
        prefix = extract(binary, isa, entry - size, size, leaf=entry_symbol(op))
    validate(op, isa, prefix)


def validate(op, isa, prefix):
    size = -SITES[op][isa][0][0]
    require(len(prefix) == size, f"{isa}: unexpected {op} caller extent")
    for offset, expected in SITES[op][isa]:
        start = size + offset
        setup = bytes.fromhex(expected)
        require(prefix[start:start + len(setup)] == setup, f"{isa}: wrong {op} argument setup")
        require(decode_call(isa, prefix, start + len(setup)) == size, f"{isa}: wrong {op} call target")

    return len(SITES[op][isa])

def validate_public_image(source, isa, raw):
    require(source_bytes(source, TARGETS[isa][0]) == raw, f"{isa}: public key image differs")


def image_at(binary, os_name, isa, children, nm, objdump, op):
    entry_name = entry_symbol(op)
    if op in ("ecdh", "decompress", "public_key"):
        size = SIZES[op][isa]
        entry = public_entry(binary, os_name, nm, size, symbol=entry_name)
        if os_name == "linux":
            raw = elf_executable_bytes(binary, entry, size)
        else:
            extract = pe_code_at if os_name == "windows" else macho_code_at
            raw = extract(binary, isa, entry, size, leaf=entry_name)
    else:
        entry, raw = region(os_name, binary, isa, entry_name, SIZES[op][isa], nm)
    code = chunks(binary, entry, raw, isa, objdump)
    targets = []
    names = children_of(op) if op in ("ecdh", "decompress", "public_key", "mul") else LEAVES
    if op == "lift_x":
        names = LIFT_CHILDREN
    for child, expected in zip(names, children, strict=True):
        start, actual = region(os_name, binary, isa, child, len(expected), nm)
        require(actual == expected, f"{binary}: {child} differs from the checked image")
        targets.append(start)
    branches = calls(code, entry, isa)
    require([address for _, address in branches] == [targets[names.index(name)] for name in children_of(op)],
            f"{binary}: {op} child targets differ")
    if op == "lift_x":
        nested = calls(chunks(binary, targets[3], children[3], isa, objdump), targets[3], isa)
        require([addr for _, addr in nested] == [targets[0], targets[0]], f"{binary}: wrong power multiplier")
    if isa == "riscv64":
        suffixes = ("1300", "1300", "1300") if op in ("ecdh", "decompress", "public_key", "mul") else ("1300", "1300", "1300", "0100")
        if op == "ecdh":
            suffixes = ("1300",) * 4
        if op == "lift_x":
            suffixes = ("1300", "1300", "1300", "0100", "1300")
        for start, image, suffix in zip([entry] + targets, (raw, *children), suffixes, strict=True):
            require(elf_executable_bytes(binary, start + len(image), 2) == bytes.fromhex(suffix),
                    f"{binary}: compressed return fetch suffix differs at {start:#x}")
    offsets = []
    regs = PUBLIC_SITES[isa][1] if op == "public_key" else REGS[isa][:len(tables_for(op))]
    if op == "lift_x":
        regs = LIFT_LITERALS[isa][1]
    if op == "ecdh":
        regs = PUBLIC_SITES[isa][1][:1]
    for loc, reg, table in zip(literal_sites(op, isa), regs, tables_for(op), strict=True):
        address = literal_address(isa, raw, entry, loc, reg)
        if os_name == "linux":
            data = elf_executable_bytes(binary, address, len(table))
        else:
            extract = pe_code_at if os_name == "windows" else macho_code_at
            data = extract(binary, isa, address, len(table), leaf=entry_name)
        require(data == table, f"{binary}: {op} field constants differ")
        offsets.append(address - entry)
    if op == "mul":
        require(offsets == [{"arm64": 3408, "x86_64": 4360, "riscv64": 3480}[isa]],
                f"{binary}: incorrect Montgomery table delta")
    if op == "public_key":
        table = PUBLIC_SITES[isa][4]
        require(offsets == [table + 104, table + 208, table], f"{binary}: public key table layout differs")
    elif op not in ("ecdh", "decompress"):
        caller_sites(binary, os_name, isa, entry, op)
    return code, tuple(offset for offset, _ in branches), [addr - entry for addr in targets], offsets


def verify_object(obj, os_name, isa, code, sites, nm, objdump, op):
    entry_name = entry_symbol(op)
    section = "__text" if os_name == "macos" else ".text"
    if op in ("ecdh", "decompress", "public_key"):
        entry = public_entry(obj, os_name, nm, SIZES[op][isa] + (4 * len(sites) if isa == "riscv64" else 0), symbol=entry_name)
    else:
        entry, _ = BINDER.symbol(obj, nm, leaf=entry_name)
    extent = SIZES[op][isa] + (4 * len(sites) if isa == "riscv64" else 0)
    text = bytes(BINDER.object_text(objdump, obj, section))
    raw = text[entry:entry + extent]
    relocs = relocs_at(obj, entry, extent, section, objdump)
    expected_relocs = []
    expected = b"".join(code)
    if isa == "riscv64":
        labels = {fields[2]: int(fields[0], 16)
                  for line in subprocess.check_output([nm, "-an", obj], text=True).splitlines()
                  if len(fields := line.split()) == 3 and fields[2].startswith(".L")}
        if op == "public_key":
            # Two relaxed calls lie between the validity branch and the epilogue.
            label, = [sym for loc, kind, sym in relocs if loc == 424 and kind == "R_RISCV_BRANCH"]
            require(labels[label] == entry + 822 + 8, f"{obj}: wrong invalid-key destination")
            expected_relocs.append((424, "R_RISCV_BRANCH", label))
            branch = int.from_bytes(expected[424:428], "little") & 0x01fff07f
            expected = expected[:424] + branch.to_bytes(4, "little") + expected[428:]
        if op == "mul":
            # The two AUIPC/JALR pairs relax to JAL before this loop back edge.
            label, = [symbol for loc, kind, symbol in relocs if loc == 246 and kind == "R_RISCV_BRANCH"]
            require(labels[label] == entry + 156, f"{obj}: wrong scalar loop destination")
            expected_relocs.append((246, "R_RISCV_BRANCH", label))
            branch = int.from_bytes(expected[238:242], "little") & 0x01fff07f
            expected = expected[:238] + branch.to_bytes(4, "little") + expected[242:]
        if op in ("lift_x", "decompress", "ecdh"):
            # Apply the same relaxation map to branches, their destinations and literal pairs.
            def unrelaxed(site):
                return site + 4 * sum(call < site for call in sites)

            branches = ((52, 682, 4), (422, 682, 4), (564, 682, 2), (622, 648, 4))
            if op == "decompress":
                branches = ((40, 582, 4),)
            if op == "ecdh":
                branches = ((42, 748, 4), (438, 748, 4))
            for site, destination, width in branches:
                kind = "R_RISCV_BRANCH" if width == 4 else "R_RISCV_RVC_BRANCH"
                offset = unrelaxed(site)
                label, = [name for loc, reloc, name in relocs if loc == offset and reloc == kind]
                require(labels[label] == entry + unrelaxed(destination), f"{obj}: wrong {op} branch destination")
                expected_relocs.append((offset, kind, label))
                bits = int.from_bytes(expected[site:site + width], "little")
                masked = bits & (0x01fff07f if width == 4 else 0xe383)
                expected = expected[:site] + masked.to_bytes(width, "little") + expected[site + width:]
        for linked, table in zip(literal_sites(op, isa), tables_for(op), strict=True):
            offset = unrelaxed(linked) if op in ("lift_x", "ecdh") else linked
            hi, = [sym for loc, kind, sym in relocs if loc == offset and kind == "R_RISCV_PCREL_HI20"]
            lo, = [sym for loc, kind, sym in relocs if loc == offset + 4 and kind == "R_RISCV_PCREL_LO12_I"]
            require(labels[lo] == entry + offset and text[labels[hi]:labels[hi] + len(table)] == table,
                    f"{obj}: literal relocation differs")
            expected_relocs.extend(((offset, "R_RISCV_PCREL_HI20", hi), (offset, "R_RISCV_RELAX", "*ABS*"),
                                    (offset + 4, "R_RISCV_PCREL_LO12_I", lo), (offset + 4, "R_RISCV_RELAX", "*ABS*")))
            pair = int.from_bytes(expected[linked:linked + 8], "little") & 0x000fffff00000fff
            expected = expected[:linked] + pair.to_bytes(8, "little") + expected[linked + 8:]
    if os_name == "macos" and isa == "x86_64":
        anchor = "crypto_secp256k1_mod_sub"
        table_base, _ = BINDER.symbol(obj, nm, leaf=anchor)
        for site, table in zip(literal_sites(op, isa), tables_for(op), strict=True):
            start = site + 3
            expected_relocs.append((start, "X86_64_RELOC_SIGNED", anchor))
            addend = raw[start:start + 4]
            loc = table_base + int.from_bytes(addend, "little", signed=True)
            require(loc >= 0 and text[loc:loc + len(table)] == table, f"{obj}: table relocation differs")
            expected = expected[:start] + addend + expected[start + 4:]
    for index, offset in reversed(tuple(enumerate(sites))):
        callee = children_of(op)[index]
        if isa == "riscv64":
            loc = offset + 4 * index
            expected_relocs.extend(((loc, "R_RISCV_CALL_PLT", callee), (loc, "R_RISCV_RELAX", "*ABS*")))
            expected = expected[:offset] + bytes.fromhex("97000000e7800000") + expected[offset + 4:]
        elif isa == "arm64" and os_name == "windows":
            expected_relocs.append((offset, "IMAGE_REL_ARM64_BRANCH26", callee))
            expected = expected[:offset] + bytes.fromhex("00000094") + expected[offset + 4:]
        elif isa == "x86_64" and os_name in ("windows", "macos"):
            kind = "X86_64_RELOC_BRANCH" if os_name == "macos" else "IMAGE_REL_AMD64_REL32"
            expected_relocs.append((offset + 1, kind, callee))
            expected = expected[:offset + 1] + bytes(4) + expected[offset + 5:]
    require(sorted(relocs) == sorted(expected_relocs), f"{obj}: unexpected {op} call relocations")
    require(raw == expected, f"{obj}: {op} bytes differ outside approved relocations")


def model_source(models, op):
    output = []
    for isa, (namespace, _) in TARGETS.items():
        name = f"Crypto.Secp256k1.Point{op.title()}Image.{namespace}"
        if op == "public_key":
            name = f"Crypto.Secp256k1.PublicKeyImage.{namespace}"
        if op == "lift_x":
            name = f"Crypto.Secp256k1.LiftXImage.{namespace}"
        if op == "decompress":
            name = f"Crypto.Secp256k1.DecompressImage.{namespace}"
        if op == "ecdh":
            name = f"Crypto.Secp256k1.ECDHImage.{namespace}"
        instructions, sites, deltas, constants = models[isa]
        offsets = [sum(map(len, instructions[:i])) for i in range(len(instructions))]
        indices = [offsets.index(loc) for loc in sites]
        output.extend([f"namespace {name}", "", "def instructions : List (Array UInt8) := ["])
        lines = ["  #[" + ", ".join(f"0x{byte:02x}" for byte in instruction) + "]" for instruction in instructions]
        if op == "lift_x":
            output.extend([",\n".join(lines) + ",", "]", ""])
            for key, value in zip(("mulTarget", "addTarget", "subTarget", "powTarget", "modulusDelta",
                                   "sevenDelta", "exponentDelta"), (*deltas, *constants), strict=True):
                output.extend([f"def {key} : Nat := {value}", ""])
            output.extend([f"def callSites : List Nat := {list(sites)}", "",
                           f"def callIndices : List Nat := {indices}", "", f"end {name}", ""])
            continue
        if op == "public_key":
            output.extend([",\n".join(lines) + ",", "]", ""])
            literals, _, reject, epilogue, _ = PUBLIC_SITES[isa]
            for key, value in zip(("mulSite", "mulInstruction", "mulTarget", "affineSite", "affineInstruction", "affineTarget", "orderSite",
                                   "generatorSite", "unitSite", "rejectSite", "rejectTarget"),
                                  (sites[0], indices[0], deltas[0], sites[1], indices[1], deltas[1], *literals, reject, epilogue), strict=True):
                output.extend([f"def {key} : Nat := {value}", ""])
            output.extend([f"end {name}", ""])
            continue
        if op in ("mul", "decompress", "ecdh"):
            output.extend([",\n".join(lines) + ",", "]", ""])
            kinds = ("lift", "affine") if op == "decompress" else ("double", "add")
            if op == "ecdh":
                kinds = ("load", "mul", "affine")
            for kind, site, index, target in zip(kinds, sites, indices, deltas, strict=True):
                output.extend([f"def {kind}Site : Nat := {site}", "", f"def {kind}Instruction : Nat := {index}",
                               "", f"def {kind}Target : Nat := {target}", ""])
            if op == "ecdh":
                for key, value in zip(("orderSite", "peerBranch", "rejectSite", "rejectTarget"),
                                      ECDH_SITES[isa], strict=True):
                    output.extend([f"def {key} : Nat := {value}", ""])
                output.extend([f"def orderDelta : Nat := {constants[0]}", ""])
            output.extend([f"end {name}", ""])
            continue
        output.extend([",\n".join(lines), "]", "", f"def callSites : List Nat := {list(sites)}",
                       f"def callIndices : List Nat := {indices}", f"def literalSites : List Nat := {list(literal_sites(op, isa))}",
                       f"def multiplyDelta : Nat := {deltas[0]}", f"def addDelta : Nat := {deltas[1]}",
                       f"def subDelta : Nat := {deltas[2]}",
                       f"def modulusDelta : Nat := {constants[0]}", f"def coefficientDelta : Nat := {constants[1]}",
                       "", f"end {name}", ""])
    return "\n".join(output)


def check(build, nm, root, *, op, generate=None, objdump="llvm-objdump"):
    entry_name = entry_symbol(op)
    model = root / f"lean/Models/Secp256k1Point{op.title()}Image.lean"
    images = IMAGES
    if op == "lift_x":
        model = root / "lean/Models/Secp256k1LiftXImage.lean"
        images = (*IMAGES, "Secp256k1ModPow")
    if op == "ecdh":
        from check_secp256k1_point_affine_linked_images import check as check_affine
        model = root / "lean/Models/Secp256k1ECDHImage.lean"
        children_first = check(build, nm, root, op="lift_x", objdump=objdump)
        children_mul = check(build, nm, root, op="mul", objdump=objdump)
        children_affine = check_affine(build, nm, root, objdump=objdump)
        images = ("Secp256k1LiftX", "Secp256k1PointMul", "Secp256k1PointAffine")
    if op in ("public_key", "decompress"):
        from check_secp256k1_point_affine_linked_images import check as check_affine
        parent, first, child = (("Decompress", "LiftX", "lift_x") if op == "decompress" else
                                ("PublicKey", "PointMul", "mul"))
        model = root / f"lean/Models/Secp256k1{parent}Image.lean"
        children_first = check(build, nm, root, op=child, objdump=objdump)
        children_affine = check_affine(build, nm, root, objdump=objdump)
        images = (f"Secp256k1{first}", "Secp256k1PointAffine")
    if op == "mul":
        for child in ("double", "add"):
            check(build, nm, root, op=child, objdump=objdump)
        images = ("Secp256k1PointDouble", "Secp256k1PointAdd")
    sources = [(root / f"lean/Models/{name}Image.lean").read_text() for name in images]
    if op == "lift_x":
        sources[-1] = re.sub(r"^def (?:callSites|multiplierOffset) .*\n", "", sources[-1], flags=re.M)
    if op == "decompress":
        sources[0] = re.sub(r"^def (?:callSites|callIndices) .*\n", "", sources[0], flags=re.M)
    reports, models = {}, {}
    with TemporaryDirectory() as scratch:
        def check_isa(isa):
            namespace, _ = TARGETS[isa]
            for os_name in ("linux",) if isa == "riscv64" else ("linux", "macos", "windows"):
                for accelerated in ((False,) if isa == "riscv64" else (False, True)):
                    target = f"{os_name}-{isa}"
                    directory = build / target
                    if accelerated:
                        target += "-sha"
                    archive = directory / ("libasm-crypto-sha.a" if accelerated else "libasm-crypto.a")
                    archive_bytes = archive.read_bytes()
                    expected = (
                        "sha256x.o" if accelerated else "sha256.o",
                        "keccak.o", "hmac.o", "aes.o", "secp256k1.o", "chacha20.o",
                        "x25519.o", "p256.o", "sha512.o", "ed25519.o",
                        "bls12381x.o" if accelerated and isa == "x86_64" else "bls12381.o",
                    )
                    children = tuple(source_bytes(src, namespace) for src in sources)
                    member = "secp256k1.o"
                    obj = directory / member
                    member_bytes = obj.read_bytes()
                    require(archive_object(archive_bytes, member, expected_members=expected) == member_bytes, f"{target}: {member} differs")
                    prefix = "_" if os_name == "macos" else ""
                    export = prefix + (entry_name if op in ("ecdh", "decompress") else PUBLIC)
                    binding = archive_binding(os_name, archive_bytes, member_bytes, export.encode(), member)
                    binary = Path(scratch) / target
                    relink(isa, os_name, archive, binary, export, "ld.lld", "lld-link", "ld64.lld")
                    actual = image_at(binary, os_name, isa, children, nm, objdump, op)
                    if op in ("public_key", "decompress", "ecdh") and generate is None:
                        validate_public_image(model.read_text(), isa, b"".join(actual[0]))
                    require(models.setdefault(isa, actual) == actual, f"{target}: incompatible {entry_name} image")
                    verify_object(obj, os_name, isa, actual[0], actual[1], nm, objdump, op)
                    result = {
                        "archive_member_entry": binding, "archive_sha256": BINDER.sha256(archive_bytes),
                        "object_sha256": BINDER.sha256(member_bytes),
                        "relink_sha256": BINDER.sha256(binary.read_bytes()),
                        "caller_sha256": BINDER.sha256(b"".join(actual[0])),
                        "callee_sha256": [BINDER.sha256(x) for x in children],
                        "call_sites": actual[1], "callee_delta": actual[2],
                        "constant_offsets": actual[3], "caller_sites": SITES[op][isa],
                    }
                    if os_name != "macos":
                        runner = directory / (("runner-sha" if accelerated else "runner") + (".exe" if os_name == "windows" else ""))
                        require(image_at(runner, os_name, isa, children, nm, objdump, op) == actual,
                                f"{target}: {entry_name} runner differs")
                        result["runner_sha256"] = BINDER.sha256(runner.read_bytes())
                        result["runner_calls"] = len(SITES[op][isa])
                    if op in ("public_key", "decompress"):
                        result["lift_x" if op == "decompress" else "multiply"] = children_first[target]
                        result["affine"] = children_affine[target]
                    if op == "ecdh":
                        result.update(lift_x=children_first[target], multiply=children_mul[target],
                                      affine=children_affine[target])
                    reports[target] = {entry_name: result}
        with ThreadPoolExecutor(max_workers=3) as pool:
            for _ in pool.map(check_isa, TARGETS):
                pass
    expected = model_source(models, op)
    if generate is not None:
        generate.write_text(expected, encoding="utf-8")
    else:
        require(model.read_text() == expected, f"secp256k1 {op} image differs from Lean")
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--op", choices=tuple(OPERATIONS), required=True)
    opts = parser.parse_args()
    print(json.dumps(check(opts.build, "llvm-nm", ROOT, op=opts.op, generate=opts.generate), sort_keys=True, indent=2))

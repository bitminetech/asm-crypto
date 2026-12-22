#!/usr/bin/env python3
"""Bind both ECDSA entries, their direct calls and constant pool in all 13 profiles."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import CORE_OBJECTS, archive_object, require
from check_hmac_key_linked_images import modeled
from check_secp256k1_projective_linked_images import (
    P, PUBLIC_SITES, ROOT, TABLES, TARGETS, archive_binding, calls, chunks,
    elf_executable_bytes, literal_address, macho_code_at, pe_code_at, source_bytes, tables_for,
)

SIZES = {"sign": {"x86_64": 0x8cd, "arm64": 0x5c8, "riscv64": 0xc56},
         "verify": {"x86_64": 0x46d, "arm64": 0x320, "riscv64": 0x74e}}
CHILDREN = {
    "point_mul": "Secp256k1PointMul", "point_affine": "Secp256k1PointAffine",
    "mod_mul": "Ed25519ScalarMul", "mod_add": "Ed25519ScalarAdd",
    "mod_sub": "Secp256k1ModSub", "point_double": "Secp256k1PointDouble",
    "mod_pow": "Secp256k1ModPow", "lift_x": "Secp256k1LiftX", "point_add": "Secp256k1PointAdd",
}
HMAC = "crypto_hmac_sha256"
PREFIX = "crypto_secp256k1_"


def profiles(build, tmp, isa):
    for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
        base = f"{system}-{isa}"
        directory = build / base
        for tag in (("",) if isa == "riscv64" else ("", "-sha")):
            archive = directory / f"libasm-crypto{tag}.a"
            if system == "macos":
                binary = tmp / (base + tag)
                subprocess.run(["ld64.lld", "-arch", isa, "-platform_version", "macos",
                                "11.0", "11.0", "-no_uuid", "-e", "_" + PREFIX + "sign",
                                "-u", "_" + PREFIX + "sign", "-o", binary, archive], check=True)
            else:
                binary = directory / ("runner" + tag + (".exe" if system == "windows" else ""))
            yield system, base + tag, archive, binary


def executable(binary, system, isa, addr, length):
    if system == "linux":
        return elf_executable_bytes(binary, addr, length)
    read = macho_code_at if system == "macos" else pe_code_at
    return read(binary, isa, addr, length, leaf=PREFIX + "sign")


def symbols(binary):
    wanted = {PREFIX + name for name in (*SIZES, *CHILDREN, "public_key")} | {HMAC, "crypto_hmac_key", "crypto_hmac_finish", "crypto_sha256"}
    result = {}
    for line in subprocess.check_output(["llvm-nm", binary], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2].removeprefix("_") in wanted:
            name = fields[2].removeprefix("_")
            require(name not in result and fields[1] in ("T", "t"), f"{binary}: bad symbol {name}")
            result[name] = int(fields[0], 16)
    require(wanted == result.keys(), f"{binary}: missing {wanted - result.keys()}")
    return result


def constants():
    order, generator, field = tables_for("public_key")
    n = int.from_bytes(order, "little")
    def word(x):
        return x.to_bytes(32, "little")
    scalar = order + (-pow(n, -1, 2**64) % 2**64).to_bytes(8, "little")
    scalar += word(2**256 % n) + word(2**512 % n)
    return (field + scalar + generator + TABLES[1] + word((7 << 256) % P) + word(P - 2)
            + word((P + 1) // 4) + word(n - 2) + word(n // 2))


def expected_calls(op, isa):
    if op == "sign":
        local = ["point_mul", "point_affine"] + ["mod_mul"] * 4
        local += ["mod_add", "mod_mul", "mod_pow", "mod_mul", "mod_mul"]
        return [HMAC] * (3 if isa == "riscv64" else 5) + [PREFIX + name for name in local]
    local = ["lift_x", "mod_mul", "mod_pow"] + ["mod_mul"] * 6
    local += ["point_mul", "point_mul", "point_add", "point_affine"]
    return [PREFIX + name for name in local]


def literal_references(isa, op, entry, code, pool):
    """Decode the PC-relative addresses used to materialize the scalar and field tables."""
    raw = b"".join(code)
    offset, result = 0, []
    for insn in code:
        word = int.from_bytes(insn, "little")
        reg = None
        if isa == "x86_64" and len(insn) == 7 and insn[1] == 0x8d and insn[2] & 0xc7 == 5:
            reg = insn[:3]
        elif isa == "arm64" and word & 0x9f000000 == 0x10000000:
            reg = word & 31
        elif isa == "riscv64" and len(insn) == 4 and word & 127 == 0x17:
            reg = (word >> 7) & 31
        if reg is not None:
            addr = literal_address(isa, raw, entry, offset, reg)
            result.append((offset, addr - pool))
        offset += len(insn)
    # p and n have 104-byte Montgomery records. G starts at 208,
    # n - 2 at 400 and the upper bound for s at 432.
    expected = [104, 208, 0, 400] if op == "sign" else [104, 432, 208, 0, 400]
    if op == "sign" and isa == "arm64":
        expected.insert(0, 0)
    if op == "sign" and isa == "riscv64":
        expected.append(432)
    require([delta for _, delta in result] == expected, f"{isa}: wrong {op} literal targets {result}")
    return result


def reject_changed_literals(isa, op, entry, code, pool, literals):
    """Changing a displacement must fail even before comparison to the Lean image."""
    position = 0
    sites = {}
    for i, part in enumerate(code):
        sites[position] = i
        position += len(part)
    for offset, _ in literals:
        index = sites[offset]
        changed = list(code)
        insn = bytearray(changed[index])
        insn[3 if isa == "x86_64" else 2] ^= 1
        changed[index] = bytes(insn)
        try:
            literal_references(isa, op, entry, changed, pool)
        except ValueError as exc:
            require("wrong " + op + " literal targets" in str(exc), f"wrong rejection reason: {exc}")
        else:
            raise ValueError(f"{isa}: changed {op} displacement at {offset:#x} was accepted")


def child_images(root, isa):
    for name, stem in CHILDREN.items():
        source = (root / f"lean/Models/{stem}Image.lean").read_text()
        if name == "mod_pow":
            source = re.sub(r"^def (?:callSites|multiplierOffset) .*\n", "", source, flags=re.M)
        yield PREFIX + name, source_bytes(source, TARGETS[isa][0])


def bind_digest(root, build, isa, system, profile, binary, nm, address):
    """Follow the signer's actual HMAC target through both helpers to the selected SHA image."""
    from check_hmac_entry_linked_images import (
        KEY, FINISH, entry_text, finish_profile, key_profile, layout, verify_entry,
    )
    variant = "-sha" if profile.endswith("-sha") else ""
    expected = modeled(root, isa, "entry")
    sites, suffix = layout(root, isa)
    entry, raw = entry_text(root, binary, isa, system, nm, len(expected), suffix)
    require(entry == address, f"{profile}: different HMAC destination")
    finish = finish_profile(root, build, isa, system, variant, binary, nm)["routines"]
    key = key_profile(root, build, isa, system, variant, binary, nm)["routines"]
    require(key["crypto_sha256"] == finish["crypto_sha256"], f"{profile}: digest targets differ")
    require(key[KEY]["object_sha256"] == finish[FINISH]["object_sha256"],
            f"{profile}: HMAC object mismatch")
    targets = {KEY: key[KEY]["entry_address"], FINISH: finish[FINISH]["entry_address"]}
    verify_entry(isa, entry, raw, expected, suffix, sites, targets)
    return {KEY: key[KEY], FINISH: finish[FINISH], "crypto_sha256": finish["crypto_sha256"]}


def inspect(isa, system, profile, archive, binary, mutations, root=ROOT, nm="llvm-nm"):
    data = archive.read_bytes()
    obj = (archive.parent / "secp256k1.o").read_bytes()
    members = list(CORE_OBJECTS)
    if profile.endswith("-sha"):
        members[0] = "sha256x.o"
        if isa == "x86_64":
            members[-1] = members[-1].replace(".o", "x.o")
    require(archive_object(data, "secp256k1.o", expected_members=tuple(members)) == obj,
            f"{profile}: wrong object in archive")
    sym = symbols(binary)
    def read(addr, length):
        return executable(binary, system, isa, addr, length)
    pool = sym[PREFIX + "public_key"] + PUBLIC_SITES[isa][4]
    require(read(pool, len(constants())) == constants(), f"{profile}: wrong constants")
    children = {HMAC: modeled(root, isa, "entry")}
    children.update(child_images(root, isa))
    for symbol, image in children.items():
        require(read(sym[symbol], len(image)) == image, f"{profile}: wrong {symbol} instructions")
    report = {"object_sha256": sha256(obj).hexdigest(), "archive_sha256": sha256(data).hexdigest(),
              "linked_sha256": sha256(binary.read_bytes()).hexdigest(), "pool": pool,
              "children": {name: {"address": sym[name], "sha256": sha256(raw).hexdigest()}
                           for name, raw in children.items()}}
    report["digest"] = bind_digest(root, archive.parent.parent, isa, system, profile, binary, nm, sym[HMAC])
    models = {}
    for op in SIZES:
        name = PREFIX + op
        binding = archive_binding(system, data, obj, (("_" if system == "macos" else "") + name).encode(),
                                  "secp256k1.o")
        entry = sym[name]
        raw = read(entry, SIZES[op][isa])
        code = chunks(binary, entry, raw, isa, "llvm-objdump")
        literals = literal_references(isa, op, entry, code, pool)
        if mutations:
            reject_changed_literals(isa, op, entry, code, pool, literals)
        branches = calls(code, entry, isa)
        names = expected_calls(op, isa)
        require([target for _, target in branches] == [sym[c] for c in names],
                f"{profile}: wrong {op} call targets")
        suffix = read(entry + len(raw), 2) if isa == "riscv64" else b""
        report[op] = {"entry": entry, "archive_binding": binding, "sha256": sha256(raw).hexdigest(),
                      "calls": branches, "literals": literals, "suffix": suffix.hex()}
        models[op] = (code, [site for site, _ in branches], [addr - entry for _, addr in branches],
                      pool - entry, suffix)
    return models, report


def render(models, op):
    def array(raw):
        return "#[" + ", ".join(f"0x{b:02x}" for b in raw) + "]"
    out = ["-- Generated by tests/runner/check_secp256k1_sign_linked_images.py", ""]
    for isa, (ns, _) in TARGETS.items():
        name = f"Crypto.Secp256k1.{op.title()}Image.{ns}"
        variants = models[isa]
        code, sites, deltas, pool, suffix = variants["linux"][op]
        offsets, loc = [], 0
        for part in code:
            offsets.append(loc)
            loc += len(part)
        indices = [offsets.index(site) for site in sites]
        out.extend([f"namespace {name}", ""])
        varies = op == "sign" and isa != "riscv64"
        if varies:
            out.extend(["inductive System where | linux | windows | macos", ""])
        out.append("def instructions" + (" (os : System)" if varies else "") + " : List (Array UInt8) := [")
        for i, part in enumerate(code):
            choices = {s: m[op][0][i] for s, m in variants.items()}
            if len(set(choices.values())) == 1:
                out.append(f"  ({array(part)} : Array UInt8)," if varies else f"  {array(part)},")
            else:
                require(varies and i in indices[:5], f"{isa}: unexpected {op} variant at {offsets[i]}")
                out.append("  (show Array UInt8 from match os with " + " ".join(f"| .{s} => {array(b)}" for s, b in choices.items()) + "),")
        out.extend(["]", "", f"def callSites : List Nat := {sites}", f"def callIndices : List Nat := {indices}",
                    f"def tableDelta : Nat := {pool}", f"def returnFetchSuffix : Array UInt8 := {array(suffix)}"])
        for system, model in variants.items():
            other, positions, targets, table, tail = model[op]
            require((list(map(len, other)), positions, table, tail) == (list(map(len, code)), sites, pool, suffix),
                    f"{isa}: inconsistent {op} layout")
            if varies:
                out.append(f"def {system}CallDeltas : List Int := {targets}")
            else:
                require(targets == deltas, f"{isa}: inconsistent {op} calls")
        if not varies:
            out.append(f"def callDeltas : List Int := {deltas}")
        out.extend(["", f"end {name}", ""])
    return "\n".join(out)


def check(build, generate=None, *, mutations=False, root=ROOT, nm="llvm-nm"):
    models, reports = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        for isa in TARGETS:
            models[isa] = {}
            for system, profile, archive, binary in profiles(build, Path(tmp), isa):
                model, reports[profile] = inspect(isa, system, profile, archive, binary, mutations, root, nm)
                require(models[isa].setdefault(system, model) == model, f"{profile}: profile differs")
    for op in SIZES:
        name = f"Secp256k1{op.title()}Image.lean"
        source = render(models, op)
        if generate is None:
            require((root / "lean/Models" / name).read_text() == source, f"stale {name}")
        else:
            (generate / name).write_text(source)
    if generate is None:
        from check_secp256k1_projective_linked_images import check as projective
        from check_secp256k1_point_affine_linked_images import check as affine
        for name, records in (("lift_x", projective(build, nm, root, op="lift_x")),
                              ("point_mul", projective(build, nm, root, op="mul")),
                              ("point_affine", affine(build, nm, root))):
            require(records.keys() == reports.keys(), f"{name}: missing profile")
            for profile, row in records.items():
                child = row[PREFIX + name]
                parent = reports[profile]
                require(child["caller_sha256"] == parent["children"][PREFIX + name]["sha256"]
                        and child["object_sha256"] == parent["object_sha256"]
                        and child["archive_sha256"] == parent["archive_sha256"],
                        f"{profile}: inconsistent {name} binding")
                parent[name] = child
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / "build")
    parser.add_argument("--generate", type=Path, help="write Lean images to this staging directory")
    parser.add_argument("--mutations", action="store_true", help="test rejection of changed literal loads")
    args = parser.parse_args()
    print(json.dumps(check(args.build, args.generate, mutations=args.mutations), indent=2, sort_keys=True))

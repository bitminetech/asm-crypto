"""Bind the migrated scalar-reduce caller and its RFC-L record to every profile."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_bls_fp6_neg_linked_images import relink
from check_ed25519_scalar_reduce_linked_images import inspect, modulus_record
from check_modular_add_linked_images import TARGETS, source_bytes
from check_arm64_artifacts import require
from ed25519_scalar_add_parent_images import REDUCE
from check_ed25519_sign_entry_image import LITERALS, image as signer_image
from check_x25519_add_linked_images import macho_code_at, pe_code_at, sha256
from check_kzg_fr_mul_linked_images import elf_executable_bytes
from check_x25519_invert_linked_images import decode_call, instruction_word, signed


def address(path, nm, symbol):
    rows = subprocess.check_output([nm, "-n", str(path)], text=True).splitlines()
    matches = [int(row.split()[0], 16) for row in rows if row.split()[-1].removeprefix("_") == symbol]
    require(len(matches) == 1, f"{path}: missing or duplicate {symbol}")
    return matches[0]


def sign_inspect(path, platform, isa, nm, model, reduction):
    entry = address(path, nm, "crypto_ed25519_sign")
    if platform == "linux":
        code = elf_executable_bytes(path, entry, len(model))
    elif platform == "macos":
        code = macho_code_at(path, isa, entry, len(model), leaf="crypto_ed25519_sign")
    else:
        code = pe_code_at(path, isa, entry, len(model), leaf="crypto_ed25519_sign")
    require(code == model, f"{path}: signing parent image differs")
    call = {"x86_64": 304, "arm64": 232, "riscv64": 196}[isa]
    require(entry + decode_call(isa, code, call) == address(path, nm, "crypto_ed25519_scalar_add"),
            f"{path}: signing parent add target differs")
    if isa == "x86_64":
        require(code[23:26] == bytes.fromhex("4c8d25"), "expected RIP-relative L address in r12")
        delta = 30 + int.from_bytes(code[26:30], "little", signed=True)
    elif isa == "arm64":
        word = instruction_word(code, 40)
        require(word & 0x9f00001f == 0x10000015, "expected ADR to x21")
        delta = 40 + signed(((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3), 21)
    else:
        upper, lower = (instruction_word(code, offset) for offset in (52, 56))
        require(upper & 0xfff == 0x917 and lower & 0xfffff == 0x90913, "expected AUIPC/ADDI to s2")
        delta = 52 + (signed(upper >> 12, 20) << 12) + signed(lower >> 20, 12)
    require(entry + delta == reduction["entry"] + reduction["modulus_delta"],
            f"{path}: signing modulus differs from checked RFC-L record")
    return {"entry": entry, "code_sha256": sha256(code), "add_delta": decode_call(isa, code, call),
            "modulus_delta": delta}



def check(build, nm, root):
    parent = REDUCE
    pool = modulus_record(root)
    records = {}
    with TemporaryDirectory() as temporary:
        for isa, (namespace, _) in TARGETS.items():
            # Bind both relinks and production runners to the signer's own Lean model.
            instructions, _ = signer_image(root, LITERALS[isa][0])
            sign = b"".join(instructions)
            expected = {
                "reduce": bytes.fromhex(parent[isa]),
                "multiply": source_bytes((root / "lean/Models/Ed25519ScalarMulImage.lean").read_text(), namespace),
                "add": source_bytes((root / "lean/Models/Ed25519ScalarAddImage.lean").read_text(), namespace),
            }
            platforms = ("linux",) if isa == "riscv64" else ("linux", "macos", "windows")
            for platform in platforms:
                target = f"{platform}-{isa}"
                folder = build / target
                for fast in ((False,) if isa == "riscv64" else (False, True)):
                    name = target + ("-sha" if fast else "")
                    library = folder / ("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
                    export = "_crypto_ed25519_public_key" if platform == "macos" else "crypto_ed25519_public_key"
                    probe = Path(temporary) / name
                    relink(isa, platform, library, probe, export, "ld.lld", "lld-link", "ld64.lld")
                    reduction = inspect(probe, platform, isa, nm, expected, pool)
                    item = {"relink": reduction,
                            "sign": sign_inspect(probe, platform, isa, nm, sign, reduction)}
                    if platform != "macos":
                        runner = folder / (("runner-sha" if fast else "runner") + (".exe" if platform == "windows" else ""))
                        item["runner"] = inspect(runner, platform, isa, nm, expected, pool)
                        item["runner_sign"] = sign_inspect(runner, platform, isa, nm, sign, item["runner"])
                    records[name] = item
    return records

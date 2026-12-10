#!/usr/bin/env python3
"""Bind staged G1 doubling, ordered calls, and field implementations to all 13 profiles."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bls_g1_double_linked_images as old
import check_bls_fp_add_standard_linked_images as add
import check_bls_fp_sub_standard_linked_images as sub
import check_bls_fp_mul_linked_images as mul
import check_bls_fp_mul_standard_images as mulstandard

ROOT = Path(__file__).resolve().parents[2]
IMAGE = ROOT / "lean/Models/BlsG1DoubleStandardImage.lean"
old.LEAF = "crypto_bls_g1_double"
old.SIZES = {"arm64": 0x288, "x86_64": 0x3cb, "riscv64": 0x192}
old.CALLEES = (add, sub, mul)
old.ORDER = (mul, mul, mul, add, mul, sub, sub, add, add, add, mul,
             add, sub, sub, mul, add, add, add, sub, add, mul)


def source(models):
 lines = ["namespace Crypto.BlsG1Double.StandardImage"]
 for isa,name in (("arm64","arm64"),("x86_64","x86"),("riscv64","riscv"),("x86_64-adx","x86ADX")):
  insns,sites,deltas = models[isa]
  lines += ["",f"def {name}Calls : List Nat := {list(sites)}"]
  for op,delta in zip(("Add","Sub","Mul"),deltas): lines += [f"def {name}{op}Delta : Int := {delta}"]
  lines += [f"def {name}Instructions : List (Array UInt8) := ["]
  lines += ["  #["+", ".join(f"0x{v:02x}" for v in chunk)+"]"+( "," if i+1<len(insns) else "") for i,chunk in enumerate(insns)]
  lines += ["]"]
 return "\n".join(lines+["", "end Crypto.BlsG1Double.StandardImage", ""])


def check(build, nm, root, *, generate=False):
 global ROOT, IMAGE
 ROOT = Path(root)
 IMAGE = ROOT / "lean/Models/BlsG1DoubleStandardImage.lean"
 old.require(Path(build).resolve() == (ROOT / "build").resolve(), "build must be candidate build")
 # These also check the child images and local pools against their pinned Lean models.
 add.check(ROOT/"build", "llvm-nm", ROOT)
 sub.check(ROOT/"build", "llvm-nm", ROOT)
 add.check(ROOT/"build", "llvm-nm", ROOT, accelerated=True)
 sub.check(ROOT/"build", "llvm-nm", ROOT, accelerated=True)
 old.require(mulstandard.extract(ROOT/"build") == mulstandard.IMAGE.read_text(), "multiply image differs")
 mul.LEAF = "crypto_bls_fp_mul_standard"
 mul.LAYOUT = {"arm64": (183,1824), "x86_64": (62,2207), "riscv64": (243,2474)}
 _, ma = mul.verify(ROOT/"build", "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
 mul.LAYOUT = {"x86_64": (62,2099)}
 _, mx = mul.verify(ROOT/"build", "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld", accelerated=True)
 mul.LAYOUT = {"arm64": (183,1824), "x86_64": (62,2207), "riscv64": (243,2474)}
 _, aa = add.verify(ROOT/"build", "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
 _, ss = sub.verify(ROOT/"build", "llvm-nm", "llvm-objdump", "ld.lld", "lld-link", "ld64.lld")
 images, reports = {}, {}
 with TemporaryDirectory() as td:
  for fast in (False, True):
   for isa in ("arm64", "x86_64", "riscv64"):
    if fast and isa == "riscv64": continue
    for osname in (("linux",) if isa == "riscv64" else ("linux","windows","macos")):
     target = f"{osname}-{isa}"; folder = ROOT/"build"/target
     member = "bls12381x.o" if fast and isa == "x86_64" else "bls12381.o"
     obj = folder/member; archive = folder/("libasm-crypto-sha.a" if fast else "libasm-crypto.a")
     add.artifacts.CORE_OBJECTS = tuple(
       ("sha256x.o" if fast and n=="sha256.o" else member if n=="bls12381.o" else n)
       for n in ("sha256.o","keccak.o","hmac.o","aes.o","secp256k1.o","chacha20.o","x25519.o","p256.o","sha512.o","ed25519.o","bls12381.o"))
     blob = archive.read_bytes(); old.require(old.BINDER.archive_object(blob,member) == obj.read_bytes(),f"{target}: archive mismatch")
     export = ("_" if osname == "macos" else "")+add.EXPORTED
     index = old.BINDER.archive_binding(osname,blob,obj.read_bytes(),export.encode(),member)
     probe = Path(td)/(target+("-fast" if fast else ""))
     old.relink(isa, osname, archive, probe, export, "ld.lld", "lld-link", "ld64.lld")
     models = {add:aa, sub:ss, mul:(mx if fast and isa=="x86_64" else ma)}
     mul.LAYOUT["x86_64"] = (62,2099 if fast and isa=="x86_64" else 2207)
     model = old.inspect(probe,osname,isa,models,"llvm-nm","llvm-objdump")
     key=isa+("-adx" if fast and isa=="x86_64" else "")
     old.require(images.setdefault(key,model)==model,f"{target}: profile differs")
     old.check_object(obj,osname,isa,model,"llvm-nm","llvm-objdump")
     if osname != "macos":
      runner=folder/("runner-sha" if fast else "runner")
      if osname=="windows": runner=folder/("runner-sha.exe" if fast else "runner.exe")
      old.require(old.inspect(runner,osname,isa,models,"llvm-nm","llvm-objdump")==model,f"{target}: runner differs")
     code, sites, deltas = model
     evidence = {"archive_member_entry": index, "archive_sha256": old.BINDER.sha256(blob),
       "object_sha256": old.BINDER.sha256(obj.read_bytes()), "relink_sha256": old.BINDER.sha256(probe.read_bytes()),
       "code_sha256": old.BINDER.sha256(b"".join(code)), "call_offsets": list(sites), "callee_deltas": list(deltas)}
     if osname != "macos": evidence["runner_sha256"] = old.BINDER.sha256(runner.read_bytes())
     reports[target+("-sha" if fast else "")] = evidence
 generated=source(images)
 if generate: IMAGE.write_text(generated)
 else: old.require(IMAGE.read_text()==generated,"doubling image differs from Lean model")
 return reports


def main():
 parser = argparse.ArgumentParser(description=__doc__)
 parser.add_argument("--generate", action="store_true")
 args = parser.parse_args()
 reports = check(ROOT / "build", "llvm-nm", ROOT, generate=args.generate)
 print(json.dumps(reports, sort_keys=True)); print("PASS canonical doubling images: 7 baseline and 6 accelerated")

if __name__ == "__main__": main()

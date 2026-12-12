#!/usr/bin/env python3
"""Produce and verify a pinned Ed25519 signing evidence manifest."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proof_replay_inputs import source_identity

ROOT = Path(__file__).resolve().parents[2]
RUNNER = ROOT / "tests/runner"
OUTPUT = ROOT / "build/verification"
NAME = "crypto_ed25519_sign"
ISAS = ("ARM64", "X86_64", "RISCV64")
MODULES = ("ARM64Equal", "X86Qualified", "RISCV64Qualified")
CLAIMS = tuple(f"Crypto.Ed25519.Sign.{isa}.ed25519_sign.equal" for isa in ISAS)
BRIDGE = tuple(f"Crypto.Ed25519.Sign.{name}" for name in ("signature_composition", "multiply", "point_encoding"))
EXPECTED = "tests/runner/lean/ExpectedEd25519Sign.lean"
AUDIT = "tests/runner/lean/CheckEd25519Sign.lean"
SCOPE = "lean/verification-scope.json"
LINUX = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
RUNTIME = ("ed25519-rfc8032.bin: 15", "ed25519-wycheproof.bin: 195", "ed25519-generated.bin: 1429")
BINDS = ("ARM64", "X86", "RISCV64")
PINS = (
    "ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3",
    "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
    "24168b5eb7ed5064adc2e5b028c88eab796b14fe",
)
INPUTS = (
    EXPECTED, AUDIT, SCOPE, "docs/reference/ed25519.md",
    "tests/runner/check_ed25519_sign_entry_image.py",
    "tests/runner/check_ed25519_sign_native.sh", "tests/runner/check_ed25519_sign_supporting_proofs.sh",
    "tests/runner/ed25519_sign_evidence.py", "tests/runner/test_ed25519_sign_entry_image.py",
    "tests/runner/generate_riscv64_sail_decode.py",
    "tests/runner/lean/Ed25519SignVectors.lean",
    *(f"tests/runner/lean/Ed25519Sign{isa}Linked.lean" for isa in BINDS),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def serialized(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args], text=True).strip()


def registration():
    scope = json.loads((ROOT / SCOPE).read_bytes())["ed25519_sign_equal"]
    reference = scope["reference"]
    require(tuple(reference[key] for key in ("rfc_text_sha256", "ethereum_ethlib_commit", "ethlib_commit"))
            == PINS and reference["entry"] == "Crypto.Reference.Ed25519SignRFC.reference",
            "signer RFC or upstream pin differs")
    require(scope["expected_statement"] == EXPECTED, "signer statement registration differs")
    targets = scope["targets"]
    expected_profiles = {
        f"{os}-{isa}{suffix}" for os in ("linux", "windows", "macos")
        for isa in ("arm64", "x86_64") for suffix in ("", "-sha")
    } | {"linux-riscv64"}
    require(set(targets) == expected_profiles, "signer must register all thirteen profiles")
    require(targets["linux-riscv64"].get("compressed_return_fetch_suffix_hex") == "1300",
            "signer RV64 continuation differs")
    for target, binding in targets.items():
        idx = next(i for i, isa in enumerate(ISAS) if isa.lower() in target)
        placement = (("windowsSha" if target.endswith("-sha") else "windowsBaseline")
                     if target.startswith("windows-") else "unix" if idx != 2 else None)
        require(binding["entries"] == [NAME] and binding["theorems"] == {NAME: CLAIMS[idx]}
                and binding["statement_modules"] == {NAME: f"lean/Proofs/Ed25519Sign/{MODULES[idx]}.lean"}
                and binding.get("link_profile") == placement, f"{target}: signer theorem or placement differs")
    section = (ROOT / "docs/reference/ed25519.md").read_text().split(f"## Function `{NAME}`\n")[1].split("\n## ", 1)[0]
    for heading in ("Arguments", "Returns", "Caller must", "Function does", "Function never", "ABI", "Proofs"):
        require(section.count(f"### {heading}\n") == 1, f"signer contract is missing {heading}")
    return scope


def manifest():
    require(git("status", "--porcelain") == "", "signer candidate checkout must be clean")
    scope = registration()
    return {
        "schema": 1, "producer": git("rev-parse", "HEAD"),
        "expected_statement_sha256": digest(ROOT / EXPECTED),
        "source_closure_sha256": source_identity(ROOT, ("Proofs.Ed25519Sign", "Proofs.SailClaimAudit"), INPUTS),
        "reference": scope["reference"], "targets": scope["targets"],
    }


def check_pin(path, approved_hash, expected):
    path, expected = path.resolve(strict=True), expected.resolve(strict=True)
    require(not path.is_relative_to(ROOT) and not expected.is_relative_to(ROOT),
            "external signer pin and typed statement must be outside the checkout")
    require(digest(path) == approved_hash, "external signer manifest digest differs")
    pin = json.loads(path.read_bytes())
    require(pin == manifest(), "candidate signer source closure or producer differs")
    require(digest(expected) == pin["expected_statement_sha256"], "independent statement digest differs")
    return pin


def check_artifacts(output):
    binding = json.loads((output / "ed25519-sign-linked.all.json").read_bytes())
    targets = registration()["targets"]
    require(set(binding) == set(targets), "linked signer profiles differ")
    for target, record in binding.items():
        artifact = record["artifacts"]["relink" if target.startswith("macos-") else "runner"]
        isa = next(arch for arch in ("arm64", "x86_64", "riscv64") if arch in target)
        expected = {"arm64": 40, "x86_64": 32, "riscv64": 32}[isa]
        require(len(artifact[f"{isa}_child_closure"]) == expected, f"{target}: incomplete transitive signer binding")
    return digest(output / "ed25519-sign-linked.all.json")


def check_audit(output):
    text = (output / "ed25519-sign-axioms.log").read_text()
    records = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", text, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    require(len(records) == 6 and set(dict(records)) == set(CLAIMS + BRIDGE), "signer axiom declarations differ")
    for name, raw in records:
        axioms = set(filter(None, raw.split(", ")))
        require(axioms <= allowed and (name not in CLAIMS or axioms == allowed), f"{name}: signer axioms differ")
    for kind, name in (("FPCR", CLAIMS[0]), ("SAIL", CLAIMS[2])):
        require(f"{kind} CLAIM PASS {name}" in text.splitlines(), f"signer {kind} positive audit is missing")
    require(not (output / "ed25519-sign-typed.log").read_bytes(), "signer statement elaboration diagnostics")
    for isa, claim in zip(ISAS, CLAIMS):
        lines = (output / f"ed25519-sign-kernel-{isa}.log").read_text().splitlines()
        group = [claim, *BRIDGE] if isa == "RISCV64" else [claim]
        require(lines == [f"Replaying {len(group)} audited declarations and their dependencies in a fresh kernel",
                          *(f"KERNEL PASS {name}" for name in group)],
                f"{isa}: signer kernel attestation differs")


def check_native(output):
    text = (output / "ed25519-sign-production.log").read_text()
    chunks = re.split(r"^(linux-[\w-]+)$", text, flags=re.M)
    require(chunks[1::2] == list(LINUX), "signer production profiles differ")
    for lines in chunks[2::2]:
        wanted = {f"PASS {name} cases" for name in RUNTIME}
        wanted.add("PASS abi crypto_ed25519_sign: kept registers, stack pointer and flags")
        require(wanted <= set(lines.splitlines()), "signer ABI guard or production vectors failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "verify", "report"))
    parser.add_argument("--pin", type=Path)
    parser.add_argument("--sha256")
    parser.add_argument("--expected", type=Path)
    args = parser.parse_args()
    if args.mode == "manifest":
        sys.stdout.buffer.write(serialized(manifest()))
        return
    pin = check_pin(args.pin, args.sha256, args.expected)
    if args.mode == "verify":
        print("EXPECTED STATEMENT PASS", pin["expected_statement_sha256"])
        print("SOURCE CLOSURE PASS", pin["source_closure_sha256"])
        print("PRODUCER PASS", pin["producer"])
        return
    artifacts_hash = check_artifacts(OUTPUT)
    check_audit(OUTPUT)
    check_native(OUTPUT)
    sys.stdout.buffer.write(serialized({"status": "pass", "manifest_sha256": args.sha256,
                                       "linked_artifacts_sha256": artifacts_hash, **pin}))


if __name__ == "__main__":
    main()

"""Validate PublicKey qualification evidence and independently elaborate its claims."""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
STEM = "ed25519-public-key"
PROFILES = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
STACK = (1424, 1424, 1504, 1504, 1664)
COUNTS = {"rfc8032": 15, "wycheproof": 195, "generated": 1429}
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
BRIDGE = (
    "Crypto.Ed25519.Expand.sha512_seed",
    "Crypto.Ed25519.PublicKey.basePointBytes_literal",
    "Crypto.Ed25519.PublicKey.basePointBytes_fields",
    "Crypto.Ed25519.PublicKey.basePointBytes_formed",
    "Crypto.Ed25519.PublicKey.rfc_scalar",
    "Crypto.Ed25519.PublicKey.rfc_child_composition",
)
FPCR = "Crypto.Ed25519.PublicKey.ARM64.Qualified.crypto_ed25519_public_key.equal"
SAIL = "Crypto.Ed25519.PublicKey.RISCV64.Qualified.crypto_ed25519_public_key.equal"
NAMESPACE = "Proofs.Ed25519PublicKey"


def validate_audits(output, claims, *, replay):
    def audit(suffix, declarations, exact):
        data = (output / f"{STEM}-{suffix}.log").read_text()
        found = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", data, re.MULTILINE)
        if len(found) != len(declarations) or {name for name, _ in found} != set(declarations):
            raise ValueError(f"Ed25519 PublicKey {suffix} declarations differ")
        for _, listed in found:
            used = set(filter(None, listed.split(", ")))
            if used - APPROVED or (exact and used != APPROVED):
                raise ValueError(f"Ed25519 PublicKey {suffix} axioms differ")
        return data

    def replayed(suffix, declarations, count):
        lines = (output / f"{STEM}-{suffix}.log").read_text().splitlines()
        size = len(declarations) // count
        header = f"Replaying {size} audited declarations and their dependencies in a fresh kernel"
        passes = [line for line in lines if line != header]
        if (len(lines) != count + len(declarations) or lines[::size + 1] != [header] * count or
                set(passes) != {f"KERNEL PASS {name}" for name in declarations}):
            raise ValueError(f"Ed25519 PublicKey {suffix} fresh kernels differ")

    if (output / f"{STEM}-typed.log").read_bytes():
        raise ValueError("Ed25519 PublicKey typed statement must elaborate without diagnostics")
    main = audit("axioms", claims, True)
    for prefix, name in [("SAIL CLAIM PASS", SAIL), ("FPCR CLAIM PASS", FPCR)]:
        if re.findall(rf"^{prefix} (.+)$", main, re.MULTILINE) != [name]:
            raise ValueError(f"Ed25519 PublicKey requires positive {prefix} evidence")
    audit("bridge-axioms", BRIDGE, False)
    if replay:
        replayed("kernel", claims, 3)
        replayed("bridge-kernel", BRIDGE, 1)


def native_checks(output):
    expected = [
        f"{profile}: PASS 1285 seeds with two guarded output patterns; stack ≤ {stack}"
        for profile, stack in zip(PROFILES, STACK)
    ]
    if (output / f"{STEM}-native.log").read_text().splitlines() != expected:
        raise ValueError("Ed25519 PublicKey direct random, edge or ABI evidence differs")
    production = (output / f"{STEM}-production.log").read_text().splitlines()
    if [line for line in production if line.startswith("linux-")] != list(PROFILES):
        raise ValueError("Ed25519 PublicKey production profiles differ")
    indices = [production.index(profile) for profile in PROFILES] + [len(production)]
    for start, stop, stack in zip(indices, indices[1:], STACK):
        required = {f"PASS ed25519-{group}.bin: {count} cases" for group, count in COUNTS.items()}
        required.update({f"PASS stack crypto_ed25519_public_key: {stack} bytes, cap 4096",
                         "PASS abi crypto_ed25519_public_key: kept registers, stack pointer and flags"})
        if not required <= set(production[start:stop]):
            raise ValueError("Ed25519 PublicKey production vectors, stack or ABI evidence differs")


def fresh_audit(root, expected, claims, *, replay):
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
        if not (root / ".lake/packages/mathlib").is_dir() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
        subprocess.run(["lake", "build", f"+{NAMESPACE}.AllEqual:olean", "+Proofs.SailClaimAudit:olean"],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
    with TemporaryDirectory(prefix=f"{STEM}-audit-") as scratch:
        out = Path(scratch)
        statement = out / "ExpectedEd25519PublicKey.lean"
        statement.write_text(expected, encoding="utf-8")
        lean = ["lake", "env", "lean", "--tstack=400000"]
        suite = ROOT / "tests/runner/lean"
        for kind, file in [
            ("typed", statement),
            ("axioms", suite / "CheckEd25519PublicKey.lean"),
            ("bridge-axioms", suite / "CheckEd25519PublicKeyBridge.lean"),
        ]:
            with (out / f"{STEM}-{kind}.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, file], cwd=root, stdout=log, check=True)
        subprocess.run([sys.executable, ROOT / "tests/runner/generate_riscv64_sail_decode.py",
                        "--output", "lean", "--module-prefix", NAMESPACE,
                        "--image", "ed25519-public-key-abi", "--check"],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
        if replay:
            options = [item for isa, unit in (("ARM64", "ARM64"), ("X86_64", "X86"), ("RISCV64", "RISCV64"))
                       for item in ("--isa-module", isa, f"{NAMESPACE}.{unit}QualifiedEqual")]
            runner = ROOT / "tests/runner/replay_audited_proofs.py"
            for group, module, routing in [("", "AllEqual", options), ("bridge-", "ReferenceBridge", [])]:
                with (out / f"{STEM}-{group}kernel.log").open("w", encoding="utf-8") as log:
                    subprocess.run([sys.executable, "-I", runner, f"{NAMESPACE}.{module}",
                                    out / f"{STEM}-{group}axioms.log", "--lean-thread-stack-kb", "400000", *routing],
                                   cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
        validate_audits(out, claims, replay=replay)

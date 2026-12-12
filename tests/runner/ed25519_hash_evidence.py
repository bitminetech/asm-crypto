"""Check Ed25519 hash native and independently elaborated proof evidence."""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


STEM = "ed25519-hash"
MODULE = "Proofs.Ed25519Hash"
PROFILES = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
STACK = (1104, 1104, 1088, 1088, 1280)
DIRECT_CASES = 542
PRODUCTION = {"rfc8032": 15, "wycheproof": 195, "generated": 1429}
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
BRIDGE = ("Crypto.Ed25519.Hash.streaming_agrees", "Crypto.Ed25519.Hash.byteList_agrees")
FPCR = "Crypto.Ed25519.Hash.ARM64.ed25519_hash.equal"
SAIL = "Crypto.Ed25519.Hash.RISCV64.ed25519_hash.equal"


def audit_declarations(log, expected, exact):
    found = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", log, re.MULTILINE)
    if len(found) != len(expected) or {name for name, _ in found} != set(expected):
        raise ValueError("Ed25519 hash axiom audit declaration set differs")
    for _, names in found:
        used = set(filter(None, names.split(", ")))
        if used - APPROVED or (exact and used != APPROVED):
            raise ValueError("Ed25519 hash axiom audit lists an unapproved set")


def validate_audits(output, claims, *, replay):
    if (output / f"{STEM}-typed.log").read_bytes():
        raise ValueError("Ed25519 hash typed statement must elaborate without diagnostics")
    main = (output / f"{STEM}-axioms.log").read_text()
    audit_declarations(main, claims, True)
    for label, name in (("SAIL CLAIM PASS", SAIL), ("FPCR CLAIM PASS", FPCR)):
        if re.findall(rf"^{label} (.+)$", main, re.MULTILINE) != [name]:
            raise ValueError(f"Ed25519 hash requires positive {label} evidence")
    audit_declarations((output / f"{STEM}-bridge-axioms.log").read_text(), BRIDGE, False)
    if replay:
        check_kernel(output / f"{STEM}-kernel.log", claims, 3)
        check_kernel(output / f"{STEM}-bridge-kernel.log", BRIDGE, 1)


def check_kernel(path, claims, kernels):
    lines = path.read_text().splitlines()
    group = len(claims) // kernels
    prefix = f"Replaying {group} audited declarations and their dependencies in a fresh kernel"
    if (len(lines) != kernels + len(claims) or lines[::group + 1] != [prefix] * kernels or
            {line for line in lines if line != prefix} != {f"KERNEL PASS {name}" for name in claims}):
        raise ValueError("Ed25519 hash fresh kernel evidence differs")


def native_checks(output):
    wanted = [line for profile, stack in zip(PROFILES, STACK) for line in (
        profile, f"PASS {DIRECT_CASES} inputs with two buffer patterns, peak stack {stack}/{stack} bytes")]
    if (output / f"{STEM}-native.log").read_text().splitlines() != wanted:
        raise ValueError("Ed25519 hash direct ABI evidence differs")
    production = (output / f"{STEM}-production.log").read_text().splitlines()
    if [line for line in production if line.startswith("linux-")] != list(PROFILES):
        raise ValueError("Ed25519 hash production profiles differ")
    indices = [production.index(profile) for profile in PROFILES] + [len(production)]
    for start, stop in zip(indices, indices[1:]):
        required = {f"PASS ed25519-{group}.bin: {count} cases" for group, count in PRODUCTION.items()}
        required.update(f"PASS abi crypto_ed25519_{name}: kept registers, stack pointer and flags"
                        for name in ("sign", "verify"))
        if not required <= set(production[start:stop]):
            raise ValueError("Ed25519 hash production vectors or callers differ")


def run_audit(root, output, expected, *, replay):
    output.mkdir(parents=True, exist_ok=True)
    runner = Path(__file__).resolve().parent
    if replay:
        if os.getenv("GITHUB_ACTIONS"):
            if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
                subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
            if not (root / ".lake/packages/mathlib").is_dir():
                subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
        subprocess.run(["lake", "build", f"+{MODULE}.AllEqual:olean", "+Proofs.SailClaimAudit:olean"],
                       cwd=root, stdout=subprocess.DEVNULL, check=True)
    for kind, source in (("typed", expected), ("axioms", runner / "lean/CheckEd25519Hash.lean"),
                         ("bridge-axioms", runner / "lean/CheckEd25519HashBridge.lean")):
        with (output / f"{STEM}-{kind}.log").open("w", encoding="utf-8") as log:
            subprocess.run(["lake", "env", "lean", "--tstack=400000", source],
                           cwd=root, stdout=log, check=True)
    if replay:
        subprocess.run([sys.executable, runner / "generate_riscv64_sail_decode.py", "--output", "lean",
                        "--module-prefix", "Proofs.RISCV64.Generated", "--image", STEM, "--check"],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
        routing = [v for isa, name in (("ARM64", "ARM64"), ("X86_64", "X86"), ("RISCV64", "RISCV64"))
                   for v in ("--isa-module", isa, f"{MODULE}.{name}Equal")]
        for prefix, module, options in (("", "AllEqual", routing), ("bridge-", "ReferenceBridge", [])):
            with (output / f"{STEM}-{prefix}kernel.log").open("w", encoding="utf-8") as log:
                subprocess.run([sys.executable, "-I", runner / "replay_audited_proofs.py", f"{MODULE}.{module}",
                                output / f"{STEM}-{prefix}axioms.log", "--lean-thread-stack-kb", "400000", *options],
                               cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)


def fresh_audit(root, expected, claims, *, replay):
    with TemporaryDirectory(prefix=f"{STEM}-audit-") as scratch:
        output = Path(scratch)
        source = output / "ExpectedEd25519Hash.lean"
        source.write_text(expected, encoding="utf-8")
        run_audit(root, output, source, replay=replay)
        validate_audits(output, claims, replay=replay)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    run_audit(root, root / "build/verification", root / "tests/runner/lean/ExpectedEd25519Hash.lean", replay=True)

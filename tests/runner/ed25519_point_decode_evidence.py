"""Independent checked evidence for the three Ed25519 decoder equality roots."""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
APPROVED = {"propext", "Quot.sound", "Classical.choice"}
FPCR_CLAIMS = {
    "Crypto.Ed25519.PointDecode.ARM64.CallerGeometry.fpcrFromOriginal",
    "Crypto.Ed25519.PointDecode.ARM64.FramedLinked.frames",
}
LINUX_PROFILES = ["linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64"]


def validate_audits(axioms, roots, kernel=None):
    for marker, expected in [("AXIOMS PASS", roots), ("FPCR FRAME PASS", FPCR_CLAIMS)]:
        entries = re.findall(rf"^{marker} ([\w.]+): \[(.*)\]$", axioms, re.MULTILINE)
        if (len(entries) != len(expected) or {name for name, _ in entries} != expected or
                any(set(value.split(", ")) - APPROVED for _, value in entries)):
            raise ValueError(f"Ed25519 point decoder {marker} audit differs")
    sail = re.findall(r"^SAIL CLAIM PASS ([\w.]+)$", axioms, re.MULTILINE)
    if sail != ["Crypto.Ed25519.PointDecode.RISCV64.crypto_ed25519_point_decode.equal"]:
        raise ValueError("Ed25519 point decoder lacks the positive Sail audit")
    if kernel is not None:
        lines = kernel.splitlines()
        header = "Replaying 1 audited declarations and their dependencies in a fresh kernel"
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.MULTILINE)
        if (lines[::2] != [header] * len(roots) or set(replayed) != roots or
                len(replayed) != len(roots) or lines[1::2] != [f"KERNEL PASS {name}" for name in replayed]):
            raise ValueError("Ed25519 point decoder requires three separate fresh kernels")


def native_checks(build):
    native = (build / "verification/ed25519-point-decode-native.log").read_text().splitlines()
    if native[::2] != LINUX_PROFILES or len(native) != 2 * len(LINUX_PROFILES):
        raise ValueError("Ed25519 point decoder requires direct ABI evidence on the five Linux profiles")
    # The x86 high-water measurement includes the 8-byte return address.
    for line, cap in zip(native[1::2], [656, 656, 704, 704, 736]):
        counts = re.fullmatch(r"PASS 244 direct point decodings with two output patterns, stack (\d+)/(\d+) bytes", line)
        if counts is None or int(counts[1]) > cap or int(counts[2]) != cap:
            raise ValueError("Ed25519 point decoder ABI counts or stack bounds differ")
    production = (build / "verification/ed25519-point-decode-production.log").read_text().splitlines()
    if [line for line in production if line.startswith("linux-")] != LINUX_PROFILES:
        raise ValueError("Ed25519 point decoder requires the five production Linux profiles")
    starts = [production.index(profile) for profile in LINUX_PROFILES] + [len(production)]
    for start, end in zip(starts, starts[1:]):
        lines = production[start:end]
        for group, count in [("rfc8032", 15), ("wycheproof", 195)]:
            if f"PASS ed25519-{group}.bin: {count} cases" not in lines:
                raise ValueError("Ed25519 point decoder production RFC/Wycheproof evidence differs")
    return {
        "decoder_linux_profiles": LINUX_PROFILES,
        "decoder_direct_cases": 244,
        "decoder_production_case_counts": {"RFC 8032": 15, "Wycheproof": 195},
        "decoder_fpcr_audit": sorted(FPCR_CLAIMS),
    }


def fresh_audit(root, expected, claims, *, replay):
    namespace = "Proofs.Ed25519PointDecode"
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
        if not (root / ".lake/packages/mathlib").is_dir() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
        subprocess.run(["lake", "build", f"+{namespace}.AllEqual:olean", "+Proofs.SailClaimAudit:olean"],
                       cwd=root, check=True)
    with TemporaryDirectory(prefix="ed25519-point-decode-audit-") as working:
        out = Path(working)
        statement = out / "ExpectedEd25519PointDecode.lean"
        statement.write_text(expected, encoding="utf-8")
        axioms = out / "axioms.log"
        lean = ["lake", "env", "lean", "--tstack=400000"]
        subprocess.run([*lean, statement], cwd=root, check=True)
        with axioms.open("w", encoding="utf-8") as log:
            subprocess.run([*lean, ROOT / "tests/runner/lean/CheckEd25519PointDecodeEqual.lean"],
                           cwd=root, stdout=log, check=True)
        kernel = None
        if replay:
            kernel_path = out / "kernel.log"
            with kernel_path.open("w", encoding="utf-8") as log:
                subprocess.run([
                    sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                    f"{namespace}.AllEqual", axioms, "--lean-thread-stack-kb", "400000",
                    "--isa-module", "ARM64", f"{namespace}.ARM64Equal",
                    "--isa-module", "X86_64", f"{namespace}.X86Equal",
                    "--isa-module", "RISCV64", f"{namespace}.RISCV64Equal",
                ], cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
            kernel = kernel_path.read_text()
        validate_audits(axioms.read_text(), claims, kernel)

"""Fixed evidence and fresh replay for Poly1305 block absorption."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
EXPECTED = "tests/runner/lean/ExpectedPoly1305Blocks.lean"
PROFILES = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
PRODUCTION = (
    ("poly1305-rfc.bin", 12), ("poly1305-generated.bin", 110),
    ("chacha20-poly1305-rfc.bin", 2), ("chacha20-poly1305-generated.bin", 1746),
    ("chacha20-poly1305-wycheproof.bin", 316),
)
FPCR_FRAME = "Crypto.Poly1305.ARM64.blocks_preservesFPCR"
REFERENCE = tuple(f"Crypto.Poly1305.{name}" for name in
                  ("blocks_empty", "blocks_native_empty", "blocks_emit_bound", "blocks_pad16_append", "blocks_marked_tail_append",
                   "blocks_full_mac", "blocks_partial_mac", "blocks_aead"))
MUTATIONS = [
    f"PASS rejected {isa} {kind} mutation"
    for isa in ("arm64", "x86_64", "riscv64")
    for kind in ("entry", "control", "status", "mac-call")
] + ["PASS rejected riscv64 return-fetch-suffix mutation"]
STACK = {"x86_64": 80, "arm64": 16, "riscv64": 32}
MODULES = (
    ("ARM64", "Proofs.Poly1305.ARM64BlocksEqual"), ("X86_64", "Proofs.Poly1305.X86BlocksEqual"),
    ("RISCV64", "Proofs.Poly1305.RISCV64BlocksEqual"),
)


def checks():
    return {"native_and_production_profiles": list(PROFILES), "linked_mutations": MUTATIONS,
            "fpcr_frame_kernel_replay": FPCR_FRAME, "reference_kernel_replay": list(REFERENCE), "direct_cases_per_profile": 688, "boundary_patterns_per_case": 2}


def registration(root, claims):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["poly1305_blocks_equal"]
    observed = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                for target, detail in scope["targets"].items()}
    reference = scope["reference"]
    if (observed != claims or scope["expected_statement"] != EXPECTED or
            reference["ethlib_commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8" or
            reference["upstream_file"] != "EthLib/Cryptography/ChaCha20Poly1305.lean" or
            reference["entries"] != ["EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator",
                                     "EthLib.Cryptography.ChaCha20Poly1305.poly1305",
                                     "EthLib.Base.ByteOrder.ofLE", "EthLib.Base.ByteOrder.toLE"]):
        raise ValueError("Poly1305 blocks routine claims or pinned EthLib reference differ")


def test_evidence(output, artifacts):
    if json.loads((output / "poly1305-blocks-artifacts.json").read_text()) != artifacts:
        raise ValueError("Poly1305 blocks routine artifacts differ from the linked build")
    if (output / "poly1305-blocks-mutations.log").read_text().splitlines() != MUTATIONS:
        raise ValueError("Poly1305 blocks routine mutations differ")
    if (output / "poly1305-blocks-fpcr-kernel.log").read_text().splitlines() != [
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {FPCR_FRAME}"]:
        raise ValueError("Poly1305 physical FPCR framing replay differs")
    if (output / "poly1305-blocks-reference-kernel.log").read_text().splitlines() != [
            f"Replaying {len(REFERENCE)} audited declarations and their dependencies in a fresh kernel",
            *(f"KERNEL PASS {claim}" for claim in REFERENCE)]:
        raise ValueError("Poly1305 block absorption reference kernel replay differs")
    direct = (output / "poly1305-blocks-direct.log").read_text().splitlines()
    if direct != [f"{p}: 688 block absorption cases, two boundary patterns, "
                  f"{STACK[p.split('-')[1]]} stack bytes" for p in PROFILES]:
        raise ValueError("Poly1305 block absorption direct ABI evidence differs")
    production = (output / "poly1305-blocks-production.log").read_text().splitlines()
    logged = [line for line in production if line in PROFILES or re.fullmatch(r"PASS .*\.bin: \d+ cases", line)]
    if logged != [line for p in PROFILES for line in (p, *(f"PASS {name}: {n} cases" for name, n in PRODUCTION))]:
        raise ValueError("Poly1305 production vectors differ")
    if sum(line.startswith("PASS abi ") for line in production) != 15 or any(
            line.startswith(("FAIL", "SKIP")) for line in production):
        raise ValueError("Poly1305 production ABI evidence differs")
    return checks()


def fresh(root, build, selected_statement, support, evidence):
    if support.get("replay_origin") is not None:
        raise ValueError("Poly1305 block absorption requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.Poly1305Blocks:olean", "+Proofs.SailClaimAudit:olean"], cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    with TemporaryDirectory(prefix="poly1305-blocks-replay-") as scratch_name:
        scratch = Path(scratch_name)
        selected = scratch / "Expected.lean"
        selected.write_text(selected_statement)
        subprocess.run([*lean, selected], cwd=root, check=True)
        audit = scratch / "axioms.log"
        audit.write_bytes(subprocess.check_output([*lean, ROOT / "tests/runner/lean/CheckPoly1305Blocks.lean"],
                                                  cwd=root))
        audit_entries = rb"(?:AXIOMS PASS |SAIL CLAIM PASS ).*$"
        if re.findall(audit_entries, audit.read_bytes(), re.MULTILINE) != re.findall(
                audit_entries, (evidence / "poly1305-blocks-axioms.log").read_bytes(), re.MULTILINE):
            raise ValueError("fresh Poly1305 blocks routine axiom audit differs")
        args = [item for isa, module in MODULES for item in ("--isa-module", isa, module)]
        subprocess.run([sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                        "Proofs.Poly1305Blocks", audit, "--lean-thread-stack-kb", "400000", *args], cwd=root, check=True)
        subprocess.run([*lean, "--run", ROOT / "tests/runner/lean/ReplayEqual.lean",
                        "Proofs.Poly1305.ARM64BlocksEqual", FPCR_FRAME], cwd=root, check=True)
        subprocess.run([*lean, "--run", ROOT / "tests/runner/lean/ReplayEqual.lean",
                        "Proofs.Poly1305.BlocksReference", *REFERENCE], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I",
            ROOT / "tests/runner/test_poly1305_blocks_linked_images.py",
            "--build", build.resolve(), "--source-root", root.resolve()], cwd=root, text=True)
        if mutations.splitlines() != MUTATIONS:
            raise ValueError("fresh Poly1305 blocks routine mutations differ")
        vectors = Path(os.getenv("POLY1305_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   POLY1305_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_poly1305_blocks_native.sh"], cwd=root, env=env, check=True)
        for log in ("poly1305-blocks-direct.log", "poly1305-blocks-production.log"):
            if (scratch / log).read_bytes() != (evidence / log).read_bytes():
                raise ValueError(f"fresh Poly1305 {log} differs")

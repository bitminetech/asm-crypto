"""Fixed evidence and fresh replay for ChaCha20 block."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_chacha20_block_linked_images import CASES

ROOT = Path(__file__).resolve().parents[2]
EXPECTED = "tests/runner/lean/ExpectedChaCha20Block.lean"
PROFILES = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
PRODUCTION = (
    ("poly1305-rfc.bin", 12), ("poly1305-generated.bin", 110),
    ("chacha20-poly1305-rfc.bin", 2), ("chacha20-poly1305-generated.bin", 1746),
    ("chacha20-poly1305-wycheproof.bin", 316),
)
FPCR_FRAME = "Crypto.ChaCha20.ARM64.FramedBlockSchedule.preservesFPCR"
MUTATIONS = [f"PASS rejected {isa} {case} mutation" for isa, cases in CASES.items() for case in cases]
STACK = {"x86_64": 8, "arm64": 32, "riscv64": 96}
MODULES = (
    ("ARM64", "Proofs.ChaCha20.ARM64BlockEqual"), ("X86_64", "Proofs.ChaCha20.X86BlockEqual"),
    ("RISCV64", "Proofs.ChaCha20.RISCV64BlockEqual"),
)


def checks():
    return {"native_and_production_profiles": list(PROFILES), "linked_mutations": MUTATIONS,
            "fpcr_frame_kernel_replay": FPCR_FRAME, "direct_cases_per_profile": 414, "boundary_patterns_per_case": 2}


def registration(root, claims):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["chacha20_block_equal"]
    observed = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                for target, detail in scope["targets"].items()}
    reference = scope["reference"]
    if (observed != claims or scope["expected_statement"] != EXPECTED or
            reference["ethlib_commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8" or
            reference["upstream_file"] != "EthLib/Cryptography/ChaCha20Poly1305.lean" or
            reference["entries"] != ["EthLib.Cryptography.ChaCha20Poly1305.block"]):
        raise ValueError("ChaCha20 block claims or pinned EthLib reference differ")


def test_evidence(output, artifacts):
    if json.loads((output / "chacha20-block-artifacts.json").read_text()) != artifacts:
        raise ValueError("ChaCha20 block artifacts differ from the linked build")
    if (output / "chacha20-block-mutations.log").read_text().splitlines() != MUTATIONS:
        raise ValueError("ChaCha20 block mutations differ")
    if (output / "chacha20-block-fpcr-kernel.log").read_text().splitlines() != [
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {FPCR_FRAME}"]:
        raise ValueError("ChaCha20 physical FPCR framing replay differs")
    direct = (output / "chacha20-block-direct.log").read_text().splitlines()
    if direct != [f"{p}: 414 ChaCha20 block cases, two boundary patterns, "
                  f"{STACK[p.split('-')[1]]} stack bytes" for p in PROFILES]:
        raise ValueError("ChaCha20 block direct ABI evidence differs")
    production = (output / "chacha20-block-production.log").read_text().splitlines()
    logged = [line for line in production if line in PROFILES or re.fullmatch(r"PASS .*\.bin: \d+ cases", line)]
    if logged != [line for p in PROFILES for line in (p, *(f"PASS {name}: {n} cases" for name, n in PRODUCTION))]:
        raise ValueError("ChaCha20 production vectors differ")
    if sum(line.startswith("PASS abi ") for line in production) != 15 or any(
            line.startswith(("FAIL", "SKIP")) for line in production):
        raise ValueError("ChaCha20 production ABI evidence differs")
    return checks()


def fresh(root, build, selected_statement, support, evidence):
    if support.get("replay_origin") is not None:
        raise ValueError("ChaCha20 block requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.ChaCha20Block:olean", "+Proofs.SailClaimAudit:olean"], cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    with TemporaryDirectory(prefix="poly1305-replay-") as scratch_name:
        scratch = Path(scratch_name)
        selected = scratch / "Expected.lean"
        selected.write_text(selected_statement)
        subprocess.run([*lean, selected], cwd=root, check=True)
        audit = scratch / "axioms.log"
        audit.write_bytes(subprocess.check_output([*lean, ROOT / "tests/runner/lean/CheckChaCha20Block.lean"], cwd=root))
        audit_entries = rb"(?:AXIOMS PASS |SAIL CLAIM PASS ).*$"
        if re.findall(audit_entries, audit.read_bytes(), re.MULTILINE) != re.findall(
                audit_entries, (evidence / "chacha20-block-axioms.log").read_bytes(), re.MULTILINE):
            raise ValueError("fresh ChaCha20 block axiom audit differs")
        args = [item for isa, module in MODULES for item in ("--isa-module", isa, module)]
        subprocess.run([sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                        "Proofs.ChaCha20Block", audit, "--lean-thread-stack-kb", "400000", *args], cwd=root, check=True)
        subprocess.run([*lean, "--run", ROOT / "tests/runner/lean/ReplayEqual.lean",
                        "Proofs.ChaCha20.ARM64BlockEqual", FPCR_FRAME], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I",
            ROOT / "tests/runner/test_chacha20_block_linked_images.py",
            "--build", build.resolve(), "--source-root", root.resolve()], cwd=root, text=True)
        if mutations.splitlines() != MUTATIONS:
            raise ValueError("fresh ChaCha20 block mutations differ")
        vectors = Path(os.getenv("CHACHA20_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   CHACHA20_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_chacha20_block_native.sh"], cwd=root, env=env, check=True)
        for log in ("chacha20-block-direct.log", "chacha20-block-production.log"):
            if (scratch / log).read_bytes() != (evidence / log).read_bytes():
                raise ValueError(f"fresh ChaCha20 {log} differs")

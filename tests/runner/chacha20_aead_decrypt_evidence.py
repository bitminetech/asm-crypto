"""Fixed evidence and fresh replay for ChaCha20-Poly1305 decryption."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_chacha20_aead_decrypt_linked_images import CASES

ROOT = Path(__file__).resolve().parents[2]
EXPECTED = "tests/runner/lean/ExpectedChaCha20AeadDecrypt.lean"
FUNCTION = "crypto_chacha20_aead_decrypt"
PROFILES = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
PRODUCTION = (
    ("poly1305-rfc.bin", 12), ("poly1305-generated.bin", 110),
    ("chacha20-poly1305-rfc.bin", 2), ("chacha20-poly1305-generated.bin", 1746),
    ("chacha20-poly1305-wycheproof.bin", 316),
)
FPCR_FRAME = "Crypto.Poly1305.ARM64.FramedAeadSchedule.preservesFPCR"
MUTATIONS = [f"PASS rejected {isa} {case} mutation" for isa, cases in CASES.items() for case in cases]
STACK = {"x86_64": 360, "arm64": 464, "riscv64": 544}
MODULES = (
    ("ARM64", "Proofs.Poly1305.ARM64DecryptStandard"), ("X86_64", "Proofs.Poly1305.X86DecryptStandard"),
    ("RISCV64", "Proofs.Poly1305.RISCV64DecryptStandard"),
)

PREFIX_REPLAYS = tuple(f"Crypto.Poly1305.{isa}.AeadTrace.openPrefix" for isa, _ in MODULES)


def checks():
    return {"native_and_production_profiles": list(PROFILES), "linked_mutations": MUTATIONS,
            "fpcr_frame_kernel_replay": FPCR_FRAME, "authentication_prefix_replays": list(PREFIX_REPLAYS), "direct_cases_per_profile": 2422, "capacities_per_layout": 5, "layouts_per_case": 2}


def registration(root, claims):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["chacha20_aead_decrypt_equal"]
    observed = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                for target, detail in scope["targets"].items()}
    reference = scope["reference"]
    modules = dict(MODULES)
    for target in scope["targets"].values():
        theorem = target["theorems"].get(FUNCTION, "")
        isa = theorem.split(".")[2] if theorem else ""
        module = modules[isa].replace(".", "/")
        if target["entries"] != [FUNCTION] or target["statement_modules"] != {FUNCTION: f"lean/{module}.lean"}:
            raise ValueError("ChaCha20-Poly1305 decryption statement module differs")
    doc = (root / "docs/reference/chacha20-poly1305.md").read_text()
    heading = f"## Function `{FUNCTION}`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one ChaCha20-Poly1305 decryption contract")
    contract = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for section in ("Caller must", "Function does", "Function never", "ABI", "Proofs"):
        if contract.count(f"### {section}\n") != 1:
            raise ValueError(f"ChaCha20-Poly1305 decryption contract lacks {section}")
    if f"[typed statement for `equal`](../../{EXPECTED})" not in contract:
        raise ValueError("ChaCha20-Poly1305 decryption lacks the typed equal link")
    if (observed != claims or scope["proof_id"] != "equal" or
            scope["baseline"] != "Crypto.Baseline.Stateless.Equal" or scope["expected_statement"] != EXPECTED or
            reference["module"] != "lean/Reference/Poly1305.lean" or
            reference["ethlib_commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8" or
            reference["upstream_file"] != "EthLib/Cryptography/ChaCha20Poly1305.lean" or
            reference["entries"] != ["EthLib.Cryptography.ChaCha20Poly1305.decrypt"]):
        raise ValueError("ChaCha20-Poly1305 decryption claims or pinned EthLib reference differ")


def test_evidence(output, artifacts):
    if json.loads((output / "chacha20-aead-decrypt-artifacts.json").read_text()) != artifacts:
        raise ValueError("ChaCha20-Poly1305 decryption artifacts differ from the linked build")
    if (output / "chacha20-aead-decrypt-mutations.log").read_text().splitlines() != MUTATIONS:
        raise ValueError("ChaCha20-Poly1305 decryption mutations differ")
    if (output / "chacha20-aead-decrypt-fpcr-kernel.log").read_text().splitlines() != [
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {FPCR_FRAME}"]:
        raise ValueError("ChaCha20 physical FPCR framing replay differs")
    prefix = (output / "chacha20-aead-decrypt-prefix-kernel.log").read_text().splitlines()
    if prefix != [line for name in PREFIX_REPLAYS for line in (
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {name}")]:
        raise ValueError("ChaCha20 authentication prefix kernel replay differs")
    direct = (output / "chacha20-aead-decrypt-direct.log").read_text().splitlines()
    if direct != [f"{p}: 2422 AEAD decryption vectors, five capacities and two layouts, "
                  f"{STACK[p.split('-')[1]]} stack bytes" for p in PROFILES]:
        raise ValueError("ChaCha20-Poly1305 decryption direct ABI evidence differs")
    production = (output / "chacha20-aead-decrypt-production.log").read_text().splitlines()
    logged = [line for line in production if line in PROFILES or re.fullmatch(r"PASS .*\.bin: \d+ cases", line)]
    if logged != [line for p in PROFILES for line in (p, *(f"PASS {name}: {n} cases" for name, n in PRODUCTION))]:
        raise ValueError("ChaCha20 production vectors differ")
    if sum(line.startswith("PASS abi ") for line in production) != 15 or any(
            line.startswith(("FAIL", "SKIP")) for line in production):
        raise ValueError("ChaCha20 production ABI evidence differs")
    return checks()


def fresh(root, build, selected_statement, support, evidence):
    if support.get("replay_origin") is not None:
        raise ValueError("ChaCha20-Poly1305 decryption requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.ChaCha20AeadDecrypt:olean", "+Proofs.SailClaimAudit:olean"], cwd=root, check=True)
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    with TemporaryDirectory(prefix="aead-decrypt-replay-") as scratch_name:
        scratch = Path(scratch_name)
        selected = scratch / "Expected.lean"
        selected.write_text(selected_statement)
        subprocess.run([*lean, selected], cwd=root, check=True)
        audit = scratch / "axioms.log"
        audit.write_bytes(subprocess.check_output([*lean, ROOT / "tests/runner/lean/CheckChaCha20AeadDecrypt.lean"], cwd=root))
        audit_entries = rb"(?:AXIOMS PASS |SAIL CLAIM PASS |PREFIX PASS ).*$"
        if re.findall(audit_entries, audit.read_bytes(), re.MULTILINE) != re.findall(
                audit_entries, (evidence / "chacha20-aead-decrypt-axioms.log").read_bytes(), re.MULTILINE):
            raise ValueError("fresh ChaCha20-Poly1305 decryption axiom audit differs")
        args = [item for isa, module in MODULES for item in ("--isa-module", isa, module)]
        subprocess.run([sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                        "Proofs.ChaCha20AeadDecrypt", audit, "--lean-thread-stack-kb", "400000", *args], cwd=root, check=True)
        subprocess.run([*lean, "--run", ROOT / "tests/runner/lean/ReplayEqual.lean",
                        "Proofs.Poly1305.ARM64DecryptStandard", FPCR_FRAME], cwd=root, check=True)
        for (_, module), name in zip(MODULES, PREFIX_REPLAYS, strict=True):
            subprocess.run([*lean, "--run", ROOT / "tests/runner/lean/ReplayEqual.lean", module, name],
                           cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I",
            ROOT / "tests/runner/test_chacha20_aead_decrypt_linked_images.py",
            "--build", build.resolve(), "--source-root", root.resolve()], cwd=root, text=True)
        if mutations.splitlines() != MUTATIONS:
            raise ValueError("fresh ChaCha20-Poly1305 decryption mutations differ")
        vectors = Path(os.getenv("CHACHA20_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   CHACHA20_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_chacha20_aead_decrypt_native.sh"], cwd=root, env=env, check=True)
        for log in ("chacha20-aead-decrypt-direct.log", "chacha20-aead-decrypt-production.log"):
            if (scratch / log).read_bytes() != (evidence / log).read_bytes():
                raise ValueError(f"fresh ChaCha20 {log} differs")

#!/usr/bin/env python3
"""Qualify crypto_sha256 against a separately selected all-profile contract."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

RUNNER = Path(__file__).resolve().parent
ROOT = RUNNER.parents[1]
sys.path.insert(0, str(RUNNER))

from check_sha256_linked_images import MODELS, check
from proof_replay_inputs import digest, source_identity
from check_lean_dependencies import check as check_dependencies
from test_reference_vectors import OFFICIAL, check_official

MODULE = "Proofs.SHA256.AllEqual"
EXPECTED = "tests/runner/lean/ExpectedSHA256.lean"
SCOPE = "lean/verification-scope.json"
REFERENCE_COMMIT = "784bccaf1632af158cbe8fd7c056137cfd6c47b8"
STANDARD = "0db3e07f58a9ba89c5b6a46925b179de265ee7e8"
FUNCTION = "crypto_sha256"
PROFILES = {}
for isa, scalar, accelerated in (
    ("arm64", "Crypto.ARM64.sha256.equal", "Crypto.SHA256.arm64_sha_equal"),
    ("x86_64", "Crypto.X86_64.sha256.equal", "Crypto.SHA256.x86_64_sha_equal"),
    ("riscv64", "Crypto.SHA256.riscv64_equal", None),
):
    for os_name in (("linux", "windows", "macos") if accelerated else ("linux",)):
        for suffix, claim in (("", scalar), ("-sha", accelerated)):
            if claim is None:
                continue
            model, *_ = MODELS[isa, suffix]
            stack = {"arm64": (416, 128), "x86_64": (512, 144), "riscv64": (480, 480)}[isa]
            PROFILES[f"{os_name}-{isa}{suffix}"] = {
                "abi": f"{isa}-core", "theorem": claim, "stack_bytes": stack[bool(suffix)],
                "symbol": ("_" if os_name == "macos" else "") + FUNCTION,
                "image": f"lean/Models/{model}.lean",
            }
CLAIMS = sorted({value["theorem"] for value in PROFILES.values()})
AUDIT = [*CLAIMS, "EthLib.Cryptography.Hash.Sha256.hash32_eq_spec"]
INPUTS = (
    EXPECTED,
    "tests/runner/sha256_equal.py",
    "tests/runner/check_sha256_linked_images.py",
    "tests/runner/check_curve25519_sub_linked_images.py",
    "tests/runner/check_hmac_linked_images.py",
    "tests/runner/check_keccak_linked_images.py",
    "tests/runner/check_riscv64_sha256_artifacts.py",
    "tests/runner/check_x86_sha256_artifacts.py",
    "tests/runner/check_arm64_artifacts.py",
    "tests/runner/test_sha256_native.py",
    "tests/generator/sha256_native_vectors.py",
    "platform/linux/platform.inc",
    "tests/runner/check_sha256_native.sh",
    "tests/runner/test_sha256_linked_images.py",
    "tests/runner/test_reference_vectors.py",
    "tests/runner/check_lean_dependencies.py",
    "tests/runner/prepare_riscv64_sail_profile.py",
    "tests/runner/abi_arm64.s",
    "tests/runner/abi_x86_64.s",
    "tests/runner/abi_riscv64.s",
)


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def manifest(root):
    spec = json.loads((root / SCOPE).read_bytes())["sha256_equal"]
    if spec != registration():
        raise ValueError("SHA-256 registration differs")
    return {
        "schema": 1,
        **spec,
        "expected_statement_sha256": digest((root / EXPECTED).read_bytes()),
        "source_closure_sha256": source_identity(root, (MODULE,), INPUTS),
    }


def registration():
    return {
        "function": FUNCTION, "claim": "equal", "module": MODULE,
        "architecture_standard_commit": STANDARD, "architecture_sections": [6, 8, 10],
        "expected_statement": EXPECTED,
        "reference": {
            "ethlib_commit": REFERENCE_COMMIT,
            "byte_entry": "EthLib.Cryptography.Hash.Sha256.hash32",
            "spec_entry": "EthLib.Cryptography.Hash.Sha256.Spec.hash",
        },
        "profiles": PROFILES,
        "sail_placement": {
            "board": "lean/Models/RISCV64SailBoard.lean",
            "contract": "lean/Proofs/RISCV64/SailPlacement.lean",
            "ram_start": "0x80000000", "ram_end_exclusive": "0x100000000",
            "environment": "RV64GC scalar board, machine mode, bare translation, PMP disabled",
            "correspondence": "Trusted Linux deployment mapping to the Sail physical memory contract",
        },
    }


def load_pin(root, path, selected_hash):
    if path.resolve().is_relative_to(root):
        raise ValueError("SHA-256 manifest must be selected outside the candidate checkout")
    raw = path.read_bytes()
    if digest(raw) != selected_hash or json.loads(raw) != manifest(root):
        raise ValueError("SHA-256 manifest and current proof identity differ")


def run(root, command, extra_env=None):
    result = subprocess.run(
        command, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env={**os.environ, "LEAN_NUM_THREADS": "2", "SOURCE_DATE_EPOCH": "0", **(extra_env or {})},
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def replay(root):
    if os.getenv("GITHUB_ACTIONS"):
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
            run(root, ["git", "submodule", "update", "--init", "--recursive"])
        if not (root / ".lake/packages/mathlib").is_dir():
            run(root, ["lake", "exe", "cache", "get"])
    check_dependencies(root)
    run(root, ["lake", "build", f"+{MODULE}:olean"])
    with TemporaryDirectory() as scratch:
        query = Path(scratch) / "ExpectedSHA256.lean"
        query.write_bytes((root / EXPECTED).read_bytes() +
                          "".join(f"\n#print axioms {name}\n" for name in AUDIT).encode())
        output = run(root, ["lake", "env", "lean", "--trust=0", "--tstack=400000", str(query)])
        found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        permitted = {"propext", "Classical.choice", "Quot.sound"}
        if {name for name, _ in found} != set(AUDIT) or any(
                set(re.split(r",\s*", axioms)) - permitted for _, axioms in found):
            raise ValueError("SHA-256 axiom audit failed")
    script = RUNNER / "lean/ReplayEqual.lean"
    output = run(root, ["lake", "env", "lean", "--trust=0", "--tstack=400000", "--run", str(script), MODULE, *AUDIT])
    if set(re.findall(r"^KERNEL PASS (.+)$", output, re.M)) != set(AUDIT):
        raise ValueError("SHA-256 fresh kernel replay is incomplete")


def native(root, build, vectors):
    check_official(vectors)
    env = {"SHA256_CANDIDATE": str(root), "SHA256_BUILD": str(build)}
    run(root, [sys.executable, "-I", str(RUNNER / "test_sha256_linked_images.py")], env)
    with TemporaryDirectory() as scratch:
        env.update(SHA256_NATIVE_OUTPUT=scratch, SHA256_PRODUCTION_VECTORS=str(vectors))
        run(root, ["sh", str(RUNNER / "check_sha256_native.sh")], env)
        logs = {}
        for name in ("sha256-native.log", "sha256-production.log"):
            raw = (Path(scratch) / name).read_bytes()
            print(raw.decode(), end="", flush=True)
            logs[name] = digest(raw)
        return logs


def receipt(root, build, selected_hash, native_logs, artifacts=None):
    if not re.fullmatch("[a-f0-9]{64}", selected_hash):
        raise ValueError("SHA-256 receipt lacks the external pin")
    m = manifest(root)
    return {
        "schema": 1, "checked": True, "function": FUNCTION, "claim": "equal",
        "git_commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
        "expected_manifest_sha256": selected_hash,
        "expected_statement_sha256": m["expected_statement_sha256"],
        "source_closure_sha256": m["source_closure_sha256"],
        "fresh_kernel": AUDIT,
        "vector_sha256": OFFICIAL,
        "native_log_sha256": native_logs,
        "profiles": PROFILES,
        "artifacts": check(build, root) if artifacts is None else artifacts,
    }


def validate_receipt(root, build, current):
    native_logs = current["native_log_sha256"]
    if set(native_logs) != {"sha256-native.log", "sha256-production.log"} or not all(
            re.fullmatch("[a-f0-9]{64}", value) for value in native_logs.values()):
        raise ValueError("SHA-256 receipt lacks native test evidence")
    if current != receipt(root, build, current["expected_manifest_sha256"], native_logs):
        raise ValueError("SHA-256 receipt does not match this build")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("manifest", "support", "check", "verify"))
    parser.add_argument("--candidate", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--vectors", type=Path, default=Path("vectors"))
    parser.add_argument("--trusted-manifest", type=Path)
    parser.add_argument("--trusted-sha256")
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    root = args.candidate.resolve()
    if args.mode == "manifest":
        sys.stdout.buffer.write(encode(manifest(root)))
        return
    build = args.build.resolve()
    vectors = args.vectors.resolve()
    if args.mode == "support":
        check(build, root)
        native(root, build, vectors)
        replay(root)
        return
    if args.trusted_manifest is None or args.trusted_sha256 is None or args.output is None:
        parser.error("check and verify require an external manifest, SHA-256 and output")
    load_pin(root, args.trusted_manifest, args.trusted_sha256)
    artifacts = check(build, root)
    logs = native(root, build, vectors)
    checked = receipt(root, build, args.trusted_sha256, logs, artifacts)
    if args.mode == "verify":
        if args.evidence is None:
            parser.error("verify requires the candidate receipt")
        if json.loads(args.evidence.read_bytes()) != checked:
            raise ValueError("SHA-256 candidate receipt differs from the current build")
    replay(root)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(encode(checked))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Qualify the exact linked crypto_hmac_finish caller contract on thirteen profiles."""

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

from check_hmac_finish_linked_images import check
from check_lean_dependencies import check as check_dependencies
from proof_replay_inputs import digest, source_identity
import sha256_equal

MODULE = "Proofs.HMACSHA256.FinishAllEqual"
EXPECTED = "tests/runner/lean/ExpectedHMACFinish.lean"
EXPECTED_RV = "tests/runner/lean/ExpectedHMACFinishRV.lean"
SCOPE = "lean/verification-scope.json"
FUNCTION = "crypto_hmac_finish"
NAMESPACE = "Crypto.HMACFinish"
KEPT_ABI = {"arm64": "AAPCS64 core", "riscv64": "RV64GC LP64D", "x86_64": "System V AMD64 core"}
STACK = {"arm64": (640, 352), "riscv64": (720, 720), "x86_64": (704, 336)}
PROFILES = {}
for isa, abi in KEPT_ABI.items():
    systems = ("linux", "windows", "macos") if isa != "riscv64" else ("linux",)
    variants = ("", "-sha") if isa != "riscv64" else ("",)
    for system in systems:
        for variant in variants:
            claim = "riscv64_equal" if isa == "riscv64" else f"{isa}_{'sha' if variant else 'scalar'}_equal"
            PROFILES[f"{system}-{isa}{variant}"] = {
                "abi": abi,
                "theorem": f"{NAMESPACE}.{claim}",
                "stack_bytes": STACK[isa][bool(variant)],
            }

FPCR = (
    f"{NAMESPACE}.arm64_framed",
)
AUDIT = sorted({
    *(profile["theorem"] for profile in PROFILES.values()),
    *FPCR,
    f"{NAMESPACE}.reference_digest",
})
VECTORS = {
    "hmac-wycheproof.bin": (66, "9d857992c3290cae018094e6d521497cf2ab9109af052b259794c1cfbd895a6a"),
    "hmac-generated.bin": (154, "efe8de3c5fc27a2e644fea1046e958a5edcee299331e338e6fe37988aad44bf0"),
    "hkdf-wycheproof.bin": (86, "7078eda34a1f832a503701f79338b2bb5242812c960c8f7ea2e25786cb5e1cb8"),
    "hkdf-generated.bin": (40, "d8d0f9baa767a56b05e5b19caea22a1fecfb9ac10507d9cd4c10fb4766365478"),
}
LINUX = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
LOGS = ("hmac-finish-native.log", "hmac-finish-production.log")
MUTATIONS = 66
INPUTS = (
    EXPECTED,
    EXPECTED_RV,
    sha256_equal.EXPECTED,
    "tests/runner/sha256_equal.py",
    "tests/runner/hmac_finish_equal.py",
    "tests/runner/check_hmac_finish_linked_images.py",
    "tests/runner/check_hmac_key_linked_images.py",
    "tests/runner/check_sha256_linked_images.py",
    "tests/runner/check_curve25519_sub_linked_images.py",
    "tests/runner/check_hmac_linked_images.py",
    "tests/runner/check_keccak_linked_images.py",
    "tests/runner/check_riscv64_sha256_artifacts.py",
    "tests/runner/check_x86_sha256_artifacts.py",
    "tests/runner/check_arm64_artifacts.py",
    "tests/runner/check_lean_dependencies.py",
    "tests/runner/proof_replay_inputs.py",
    "tests/runner/lean/ReplayEqual.lean",
    "tests/runner/check_hmac_finish_native.sh",
    "tests/runner/test_hmac_finish_native.py",
    "tests/runner/test_hmac_finish_tick.py",
    "tests/runner/runner.c",
    "tests/generator/hmac_finish_native_vectors.py",
    "tests/runner/abi_arm64.s",
    "tests/runner/abi_x86_64.s",
    "tests/runner/abi_riscv64.s",
    "include/crypto.inc",
    "include/hmac.inc",
    "platform/build-all.sh",
    "platform/check.py",
    "platform/linux/Dockerfile",
    *(f"platform/{os_name}/{source}" for os_name in ("linux", "windows", "macos")
      for source in ("platform.inc", "build.sh")),
    "asm/core/arm64/sha256x.s",
    "asm/core/x86_64/sha256x.s",
    *(f"asm/core/{isa}/{routine}.s" for isa in KEPT_ABI for routine in ("hmac", "sha256")),
    "docs/reference/hmac.md",
)


def registration():
    return {
        "function": FUNCTION,
        "claim": "equal",
        "module": MODULE,
        "architecture_standard_commit": "0db3e07f58a9ba89c5b6a46925b179de265ee7e8",
        "architecture_sections": [6, 8, 10],
        "expected_statement": EXPECTED,
        "expected_rv_statement": EXPECTED_RV,
        "reference": {
            "ethlib_commit": "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
            "entry": "EthLib.Cryptography.Hash.Sha256.hash32 (EthLib.Cryptography.Hash.Hmac.xorPad packedK0 EthLib.Cryptography.Hash.Hmac.OPAD ++ EthLib.Cryptography.Hash.Sha256.hash inner)",
            "upstream_file": "EthLib/Cryptography/Hash/Hmac.lean",
        },
        "profiles": PROFILES,
        "callee": {
            "function": sha256_equal.FUNCTION,
            "module": sha256_equal.MODULE,
            "expected_statement": sha256_equal.EXPECTED,
            "profiles": {name: profile["theorem"] for name, profile in sha256_equal.PROFILES.items()},
        },
        "sail_placement": {
            "board": "lean/Models/RISCV64SailBoard.lean",
            "contract": "lean/Proofs/HMACSHA256/RISCV64FinishSailPlacement.lean",
            "ram_start": "0x80000000",
            "ram_end_exclusive": "0x100000000",
            "environment": "RV64GC scalar board, machine mode, bare translation, PMP disabled",
        },
    }


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def manifest(root):
    all_specs = json.loads((root / SCOPE).read_bytes())
    spec = all_specs["hmac_finish_equal"]
    if all_specs["sha256_equal"] != sha256_equal.registration():
        raise ValueError("same-profile SHA-256 registration differs")
    if spec != registration():
        raise ValueError("HMAC finish registration differs")
    return {
        "schema": 1,
        **spec,
        "expected_statement_sha256": digest((root / EXPECTED).read_bytes()),
        "expected_rv_statement_sha256": digest((root / EXPECTED_RV).read_bytes()),
        "callee_expected_statement_sha256": digest((root / sha256_equal.EXPECTED).read_bytes()),
        "source_closure_sha256": source_identity(root, (MODULE,), INPUTS),
    }


def run(root, command, extra_env=None):
    result = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env={**os.environ, "SOURCE_DATE_EPOCH": "0", "LEAN_NUM_THREADS": "2", **(extra_env or {})})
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
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="hmac-finish-expected-") as scratch:
        rv_query = Path(scratch) / Path(EXPECTED_RV).name
        rv_query.write_bytes((root / EXPECTED_RV).read_bytes())
        run(root, [*lean, str(rv_query)])
        for expected, declarations in ((EXPECTED, AUDIT), (sha256_equal.EXPECTED, sha256_equal.AUDIT)):
            query = Path(scratch) / Path(expected).name
            query.write_bytes((root / expected).read_bytes() +
                              "".join(f"\n#print axioms {name}\n" for name in declarations).encode())
            output = run(root, [*lean, str(query)])
            audit = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
            if {name for name, _ in audit} != set(declarations) or any(
                    set(filter(None, re.split(r",\s*", axioms))) - permitted for _, axioms in audit):
                raise ValueError(f"{expected} axiom audit failed")
    declarations = [*AUDIT, *sha256_equal.AUDIT]
    log = run(root, [*lean, "--run", str(RUNNER / "lean/ReplayEqual.lean"), MODULE, *declarations])
    if set(re.findall(r"^KERNEL PASS (.+)$", log, re.M)) != set(declarations):
        raise ValueError("HMAC finish or same-profile SHA-256 fresh kernel replay is incomplete")


def linked(root, build):
    preliminary = check(build, root, mutations=True)
    artifacts = check(build, root)
    if preliminary.keys() != PROFILES.keys() or encode(preliminary) != encode(artifacts):
        raise ValueError("HMAC finish preflight and final linked profiles differ")
    print(f"PASS linked HMAC finish images on {len(artifacts)} profiles and {MUTATIONS} rejected mutations", flush=True)
    return artifacts


def native(root, build, vectors, docker_image=None):
    for name, (_, expected) in VECTORS.items():
        if digest((vectors / name).read_bytes()) != expected:
            raise ValueError(f"unexpected production vector contents: {name}")
    with TemporaryDirectory(prefix="hmac-finish-evidence-") as scratch:
        environment = {
            "HMAC_FINISH_BUILD": str(build), "HMAC_FINISH_NATIVE_OUTPUT": scratch,
            "HMAC_FINISH_VECTORS": str(vectors), "HMAC_FINISH_CANDIDATE": str(root),
        }
        command = [str(RUNNER / "check_hmac_finish_native.sh")]
        if docker_image:
            command = [
                "sudo", "-n", "docker", "run", "--rm",
                "--user", f"{os.getuid()}:{os.getgid()}",
                "--workdir", str(root), "--env", "SOURCE_DATE_EPOCH=0",
                "--env", "LEAN_NUM_THREADS=2",
                *(arg for key, value in environment.items() for arg in ("--env", f"{key}={value}")),
                *(arg for path in {root, build, vectors, RUNNER, RUNNER.parent / "generator", Path(scratch)}
                  for arg in ("--volume", f"{path}:{path}")),
                docker_image, *command,
            ]
        run(root, command, environment)
        raw_logs = {name: (Path(scratch) / name).read_bytes() for name in LOGS}
    for raw in raw_logs.values():
        print(raw.decode(), end="", flush=True)
    expected_direct = [
        line for target in LINUX for line in (
            target,
            f"PASS 6150 HMAC finish ABI, guard and MAC cases within {PROFILES[target]['stack_bytes']} stack bytes",
        )
    ]
    if raw_logs[LOGS[0]].decode().splitlines() != expected_direct:
        raise ValueError("HMAC finish direct ABI evidence differs")
    production = raw_logs[LOGS[1]].decode().splitlines()
    cases = [line for line in production if line in LINUX or re.fullmatch(r"PASS .*\.bin: \d+ cases", line)]
    if cases != [line for target in LINUX for line in (target, *(f"PASS {name}: {n} cases" for name, (n, _) in VECTORS.items()))]:
        raise ValueError("HMAC finish caller production vector evidence differs")
    if sum(line.startswith("PASS abi ") for line in production) != 15 or any(
            line.startswith(("FAIL", "SKIP")) for line in production):
        raise ValueError("HMAC and HKDF caller ABI evidence differs")
    return {name: digest(raw) for name, raw in raw_logs.items()}


def receipt(root, build, pin, logs, artifacts=None):
    if not re.fullmatch(r"[a-f0-9]{64}", pin):
        raise ValueError("HMAC finish receipt lacks the external pin")
    m = manifest(root)
    return {
        "schema": 1,
        "checked": True,
        "function": FUNCTION,
        "claim": "equal",
        "git_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
        "expected_manifest_sha256": pin,
        "expected_statement_sha256": m["expected_statement_sha256"],
        "expected_rv_statement_sha256": m["expected_rv_statement_sha256"],
        "source_closure_sha256": m["source_closure_sha256"],
        "fresh_kernel": AUDIT,
        "callee_fresh_kernel": sha256_equal.AUDIT,
        "callee_expected_statement_sha256": m["callee_expected_statement_sha256"],
        "linked_mutations": MUTATIONS,
        "vector_sha256": {name: sha for name, (_, sha) in VECTORS.items()},
        "native_log_sha256": logs,
        "profiles": PROFILES,
        "artifacts": check(build, root) if artifacts is None else artifacts,
    }


def validate_receipt(root, build, current, artifacts=None):
    logs = current["native_log_sha256"]
    if set(logs) != set(LOGS) or not all(re.fullmatch(r"[a-f0-9]{64}", value) for value in logs.values()):
        raise ValueError("HMAC finish receipt lacks native test evidence")
    if current != receipt(root, build, digest(encode(manifest(root))), logs, artifacts):
        raise ValueError("HMAC finish receipt does not match this build")


def test_receipt_binding(root, build, current, artifacts):
    validate_receipt(root, build, current, artifacts)
    claims = {
        "wrong helper": {**current, "function": "crypto_hmac_key"},
        "wrong statement": {**current, "expected_statement_sha256": "0" * 64},
        "wrong callee": {**current, "callee_expected_statement_sha256": "0" * 64},
        "missing callee replay": {**current, "callee_fresh_kernel": []},
        "missing RV pin": {k: v for k, v in current.items() if k != "expected_rv_statement_sha256"},
        "missing SHA profile": {**current, "artifacts": {
            k: v for k, v in artifacts.items() if k != "windows-arm64-sha"}},
    }
    for description, mutated in claims.items():
        try:
            validate_receipt(root, build, mutated, artifacts)
        except (KeyError, ValueError):
            continue
        raise ValueError(f"accepted HMAC finish receipt mutation: {description}")
    print(f"PASS {len(claims)} HMAC finish receipt mutations", flush=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "support", "check", "verify"))
    parser.add_argument("--candidate", type=Path, default=ROOT)
    parser.add_argument("--build", type=Path, default=Path("build"))
    parser.add_argument("--vectors", type=Path, default=Path("vectors"))
    parser.add_argument("--trusted-manifest", type=Path)
    parser.add_argument("--trusted-sha256")
    parser.add_argument("--native-docker", help="Docker image for the cross-compiled native tests")
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    root = args.candidate.resolve()
    if args.action == "prepare":
        sys.stdout.buffer.write(encode(manifest(root)))
        return
    build = args.build.resolve()
    vectors = args.vectors.resolve()
    if args.action == "support":
        artifacts = linked(root, build)
        logs = native(root, build, vectors, args.native_docker)
        pin = digest(encode(manifest(root)))
        test_receipt_binding(root, build, receipt(root, build, pin, logs, artifacts), artifacts)
        replay(root)
        return
    if args.trusted_manifest is None or args.trusted_sha256 is None:
        parser.error("check and verify require a manifest and SHA-256 selected outside the candidate")
    if args.trusted_manifest.resolve().is_relative_to(root):
        raise ValueError("HMAC finish manifest must reside outside the candidate")
    raw = args.trusted_manifest.read_bytes()
    if digest(raw) != args.trusted_sha256 or raw != encode(manifest(root)):
        raise ValueError("HMAC finish manifest differs from the pinned proof identity")
    if args.action == "verify" and args.evidence is None:
        parser.error("verify requires the candidate receipt")
    artifacts = linked(root, build)
    logs = native(root, build, vectors, args.native_docker)
    checked = receipt(root, build, args.trusted_sha256, logs, artifacts)
    test_receipt_binding(root, build, checked, artifacts)
    if args.action == "verify" and json.loads(args.evidence.read_bytes()) != checked:
        raise ValueError("HMAC finish candidate receipt differs from the detached build")
    replay(root)
    output = args.output or build / "verification" / "checked-equal-hmac-finish.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(encode(checked))


if __name__ == "__main__":
    main()

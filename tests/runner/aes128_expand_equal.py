#!/usr/bin/env python3
"""Qualify the linked AES key expansion on all thirteen build profiles."""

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

from check_aes128_expand_linked_images import MUTATIONS, verify as check
from check_lean_dependencies import check as check_dependencies
from proof_replay_inputs import digest, source_identity

MODULE = "Proofs.AES128Expand"
EXPECTED = "tests/runner/lean/ExpectedAES128Expand.lean"
FUNCTION = "crypto_aes128_expand"
NAMESPACE = "Crypto.AES128CTR"
ISAS = {
    "arm64": ("ARM64", "AAPCS64 core", 624, 62835),
    "riscv64": ("RISCV64", "RV64GC LP64D", 672, 277810),
    "x86_64": ("X86_64", "System V AMD64 core", 664, 346521),
}
PROFILES = {
    f"{system}-{isa}{variant}": {
        "abi": abi, "theorem": f"{NAMESPACE}.{namespace}.aes128_expand.equal",
        "stack_bytes": stack, "instruction_budget": budget,
    }
    for isa, (namespace, abi, stack, budget) in ISAS.items()
    for system in (("linux",) if isa == "riscv64" else ("linux", "macos", "windows"))
    for variant in (("",) if isa == "riscv64" else ("", "-sha"))
}
FPCR = f"{NAMESPACE}.ARM64.expand_preserves_fpcr"
AUDIT = sorted({profile["theorem"] for profile in PROFILES.values()})
LAYOUT = [f"{NAMESPACE}.{theorem}" for theorem in ("schedulePlanes_block", "mix_blocks_determine_planes")]
VECTORS = {
    "aes-kat.bin": (284, "3b4b090664bf0e380ab2fdc04acaf0b8a5c32bf623364aa6c4f4adfea8ff32aa"),
    "aes-ctr-generated.bin": (80, "6b418de763a953847ae0beaf74908782b8fcc85ab6de4cbf479ab83d1673b9cc"),
    "gcm-cavp.bin": (750, "eeeae1e1862f375592f3cd3eacfc0c11c268b5ed3a27abf44e8aa085e135cc25"),
    "gcm-generated.bin": (685, "8e2ef159428e375b3d292a494bedc9e328110a724dcaacb6fa9a36e6818384e8"),
    "gcm-wycheproof.bin": (67, "44e8af507c79f3b6f0833759fbc9dc56de5378a857b4a3b2a588b670b42761fb"),
}
LINUX = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
LOGS = ("aes128-expand-direct.log", "aes128-expand-production.log")
INPUTS = (
    EXPECTED,
    "tests/runner/lean/ReplayEqual.lean",
    "tests/runner/aes128_expand_equal.py",
    "tests/runner/hmac_equal.py",
    "tests/runner/read_equal_manifest.py",
    "tests/runner/tick_tables.py",
    "tests/runner/test_aes128_expand_tick.py",
    "tests/runner/check_aes128_expand_linked_images.py",
    "tests/runner/check_aes128_sbox_linked_images.py",
    "tests/runner/check_aes128_ctr_linked_images.py",
    "lean/Models/AES128GCMAEImage.lean",
    "lean/Models/AES128GCMADImage.lean",
    "tests/runner/check_bls_fp6_neg_linked_images.py",
    "tests/runner/check_curve25519_sub_linked_images.py",
    "tests/runner/check_hmac_key_linked_images.py",
    "tests/runner/check_hmac_linked_images.py",
    "tests/runner/check_arm64_artifacts.py",
    "tests/runner/check_keccak_linked_images.py",
    "tests/runner/check_x86_sha256_artifacts.py",
    "tests/runner/check_lean_dependencies.py",
    "tests/runner/proof_replay_inputs.py",
    "tests/runner/check_aes128_expand_native.sh",
    "tests/runner/aes128_expand_abi.c",
    "tests/runner/runner.c",
    "tests/generator/aes128_expand.py",
    "docs/reference/aes.md",
    "include/aes.inc",
    "platform/build-all.sh",
    "platform/check.py",
    "platform/linux/Dockerfile",
    *(f"tests/runner/abi_{isa}.s" for isa in ISAS),
    *(f"asm/core/{isa}/aes.s" for isa in ISAS),
    *(f"platform/{system}/{source}" for system in ("linux", "macos", "windows")
      for source in ("build.sh", "platform.inc")),
)


def registration():
    return {
        "function": FUNCTION,
        "claim": "equal",
        "module": MODULE,
        "architecture_standard_commit": "0db3e07f58a9ba89c5b6a46925b179de265ee7e8",
        "architecture_sections": [6, 8, 10],
        "expected_statement": EXPECTED,
        "reference": {
            "ethlib_commit": "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
            "entry": "EthLib.Cryptography.Aes.keyExpansion",
            "upstream_file": "EthLib/Cryptography/Aes/Block.lean",
        },
        "profiles": PROFILES,
        "sail_placement": {
            "board": "lean/Models/RISCV64SailBoard.lean",
            "ram_start": "0x80000000",
            "ram_end_exclusive": "0x100000000",
            "environment": "RV64GC scalar board, machine mode, bare translation, PMP disabled",
        },
    }


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def manifest(root):
    scopes = json.loads((root / "lean/verification-scope.json").read_bytes())
    spec = scopes["aes128_expand_equal"]
    if spec != registration():
        raise ValueError("AES key expansion registration differs")
    doc = (root / "docs/reference/aes.md").read_text()
    contract = doc.split(f"## Function `{FUNCTION}`\n", 1)[1].split("\n## ", 1)[0]
    for heading in ("Caller must", "Function does", "Function never", "ABI", "Proofs"):
        if contract.count(f"### {heading}\n") != 1:
            raise ValueError(f"AES key expansion contract lacks {heading}")
    if f"[typed statement for `equal`](../../{EXPECTED})" not in contract:
        raise ValueError("AES key expansion contract lacks the typed equal link")
    return {
        "schema": 1,
        **spec,
        "expected_statement_sha256": digest((root / EXPECTED).read_bytes()),
        "source_closure_sha256": source_identity(root, (MODULE,), INPUTS),
    }


def run(root, command, extra_env=None):
    result = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env={**os.environ, "SOURCE_DATE_EPOCH": "0", "LEAN_NUM_THREADS": "2", **(extra_env or {})})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def replay(root):
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        run(root, ["lake", "exe", "cache", "get"])
    check_dependencies(root)
    run(root, ["lake", "build", f"+{MODULE}:olean"])
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    declarations = [*AUDIT, *LAYOUT, FPCR]
    with TemporaryDirectory(prefix="aes128-expand-expected-") as scratch:
        query = Path(scratch) / Path(EXPECTED).name
        query.write_bytes((root / EXPECTED).read_bytes() +
                          "".join(f"\n#print axioms {name}\n" for name in declarations).encode())
        output = run(root, [*lean, str(query)])
        if "SAIL CLAIM PASS Crypto.AES128CTR.RISCV64.aes128_expand.equal" not in output:
            raise ValueError("AES key expansion registered Sail execution audit failed")
        audit = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
        if {name for name, _ in audit} != set(declarations) or any(
                set(filter(None, re.split(r",\s*", axioms))) - allowed for _, axioms in audit):
            raise ValueError("AES key expansion axiom audit failed")
    for names in ([name] for name in declarations):
        log = run(root, [*lean, "--run", str(RUNNER / "lean/ReplayEqual.lean"), MODULE, *names])
        if re.findall(r"^KERNEL PASS (.+)$", log, re.M) != names:
            raise ValueError("AES key expansion fresh kernel replay is incomplete")


def linked(root, build):
    with TemporaryDirectory(prefix="aes128-expand-platform-") as scratch:
        setup = Path(scratch)
        for name in ("README.md", "docs", "platform"):
            (setup / name).symlink_to(root / name)
        (setup / "build").mkdir()
        for target in sorted({profile.removesuffix("-sha") for profile in PROFILES}):
            directory = setup / "build" / target
            directory.mkdir()
            for archive in (build / target).glob("libasm-crypto*.a"):
                (directory / archive.name).symlink_to(archive)
        run(setup, [sys.executable, "-I", str(ROOT / "platform/check.py")])
    mutated = check(build, root, check_mutations=True)
    artifacts = check(build, root)
    if artifacts.keys() != PROFILES.keys() or mutated != artifacts:
        raise ValueError("AES key expansion preflight and final linked profiles differ")
    print(f"PASS linked AES key expansion images on {len(artifacts)} profiles and {MUTATIONS} rejected mutations", flush=True)
    return artifacts


def native(root, build, vectors, docker_image=None):
    for name, (_, expected) in VECTORS.items():
        if digest((vectors / name).read_bytes()) != expected:
            raise ValueError(f"unexpected production vector contents: {name}")
    with TemporaryDirectory(prefix="aes128-expand-evidence-") as scratch:
        environment = {
            "ASM_CRYPTO_BUILD": str(build), "ASM_CRYPTO_VERIFICATION_OUTPUT": scratch,
            "AES128_EXPAND_VECTORS": str(vectors), "AES128_EXPAND_CANDIDATE": str(root),
        }
        command = [str(RUNNER / "check_aes128_expand_native.sh")]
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
            "aes-expand-fips.bin passed 1 case in all 11 round keys and 64 lanes",
            "aes-expand-independent.bin passed 386 cases in all 11 round keys and 64 lanes",
        )
    ]
    if raw_logs[LOGS[0]].decode().splitlines() != expected_direct:
        raise ValueError("AES key expansion direct ABI evidence differs")
    production = raw_logs[LOGS[1]].decode().splitlines()
    cases = [line for line in production if line in LINUX or re.fullmatch(r"PASS .*\.bin: \d+ cases", line)]
    if cases != [line for target in LINUX for line in (target, *(f"PASS {name}: {n} cases" for name, (n, _) in VECTORS.items()))]:
        raise ValueError("AES key expansion caller production vector evidence differs")
    if sum(line.startswith("PASS abi ") for line in production) != 15 or any(
            line.startswith(("FAIL", "SKIP")) for line in production):
        raise ValueError("AES CTR ABI evidence differs")
    return {name: digest(raw) for name, raw in raw_logs.items()}


def receipt(root, build, pin, logs, artifacts=None):
    if not re.fullmatch(r"[a-f0-9]{64}", pin):
        raise ValueError("AES key expansion receipt lacks the external pin")
    m = manifest(root)
    return {
        "schema": 1,
        "checked": True,
        "function": FUNCTION,
        "claim": "equal",
        "git_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
        "expected_manifest_sha256": pin,
        "expected_statement_sha256": m["expected_statement_sha256"],
        "source_closure_sha256": m["source_closure_sha256"],
        "fresh_kernel": [*AUDIT, *LAYOUT, FPCR],
        "linked_mutations": MUTATIONS,
        "vector_sha256": {name: sha for name, (_, sha) in VECTORS.items()},
        "native_log_sha256": logs,
        "profiles": PROFILES,
        "artifacts": check(build, root) if artifacts is None else artifacts,
    }


def validate_receipt(root, build, current, artifacts=None):
    logs = current["native_log_sha256"]
    if set(logs) != set(LOGS) or not all(re.fullmatch(r"[a-f0-9]{64}", value) for value in logs.values()):
        raise ValueError("AES key expansion receipt lacks native test evidence")
    if current != receipt(root, build, digest(encode(manifest(root))), logs, artifacts):
        raise ValueError("AES key expansion receipt does not match this build")


def test_receipt_binding(root, build, current, artifacts):
    validate_receipt(root, build, current, artifacts)
    variants = {
        "wrong helper": {**current, "function": "crypto_aes128_bitslice"},
        "wrong statement": {**current, "expected_statement_sha256": "0" * 64},
        "wrong closure": {**current, "source_closure_sha256": "0" * 64},
        "missing FPCR replay": {**current, "fresh_kernel": AUDIT},
        "missing SHA profile": {**current, "artifacts": {
            key: value for key, value in artifacts.items() if key != "windows-arm64-sha"}},
    }
    for description, mutated in variants.items():
        try:
            validate_receipt(root, build, mutated, artifacts)
        except (KeyError, ValueError):
            continue
        raise ValueError(f"accepted AES key expansion receipt mutation: {description}")
    print(f"PASS {len(variants)} AES key expansion receipt mutations", flush=True)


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
        raise ValueError("AES key expansion manifest must reside outside the candidate")
    raw = args.trusted_manifest.read_bytes()
    if digest(raw) != args.trusted_sha256 or raw != encode(manifest(root)):
        raise ValueError("AES key expansion manifest differs from the pinned proof identity")
    if args.action == "verify" and args.evidence is None:
        parser.error("verify requires the candidate receipt")
    artifacts = linked(root, build)
    logs = native(root, build, vectors, args.native_docker)
    checked = receipt(root, build, args.trusted_sha256, logs, artifacts)
    test_receipt_binding(root, build, checked, artifacts)
    if args.action == "verify" and json.loads(args.evidence.read_bytes()) != checked:
        raise ValueError("AES key expansion candidate receipt differs from the detached build")
    replay(root)
    output = args.output or build / "verification" / "checked-equal-aes128-expand.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(encode(checked))


if __name__ == "__main__":
    main()

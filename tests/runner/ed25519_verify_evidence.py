#!/usr/bin/env python3
"""Qualify the linked Ed25519 verifier and replay its typed claims."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
RUNNER = ROOT / "tests/runner"
NAME = "crypto_ed25519_verify"
EXPECTED = "tests/runner/lean/ExpectedEd25519Verify.lean"
ISAS = ("ARM64", "X86_64", "RISCV64")
MODULES = ("ARM64Standard", "X86Standard", "RISCV64Standard")
CLAIMS = tuple(f"Crypto.Ed25519.Verify.{isa}.ed25519_verify.equal" for isa in ISAS)
SERIAL = tuple(f"Crypto.Ed25519.Verify.{isa}.equal_serial" for isa in ISAS)
BRIDGE = ("Crypto.Ed25519.Verify.reference_comparison", "Crypto.Ed25519.Verify.accepted_composition")
SUPPORTING = SERIAL + BRIDGE
LINUX = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
PINS = (
    "ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3",
    "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
    "24168b5eb7ed5064adc2e5b028c88eab796b14fe",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def registration(root):
    scope = json.loads((root / "lean/verification-scope.json").read_bytes())["ed25519_verify_equal"]
    ref = scope["reference"]
    require(tuple(ref[key] for key in ("rfc_text_sha256", "ethereum_ethlib_commit", "ethlib_commit")) == PINS
            and ref["entry"] == "Crypto.Reference.Ed25519VerifyRFC.reference", "verifier reference pins differ")
    require(scope["expected_statement"] == EXPECTED
            and scope["expected_manifest_variable"] == "ED25519_VERIFY_EXPECTED_MANIFEST_B64"
            and scope["expected_manifest_sha256_variable"] == "ED25519_VERIFY_EXPECTED_MANIFEST_SHA256",
            "verifier statement registration differs")
    targets = scope["targets"]
    profiles = {f"{os}-{isa}{suffix}" for os in ("linux", "windows", "macos")
                for isa in ("arm64", "x86_64") for suffix in ("", "-sha")} | {"linux-riscv64"}
    require(set(targets) == profiles, "verifier requires thirteen profiles")
    require(targets["linux-riscv64"].get("compressed_return_fetch_suffix_hex") == "1300",
            "verifier Sail continuation differs")
    for target, binding in targets.items():
        index = next(i for i, isa in enumerate(ISAS) if isa.lower() in target)
        placement = (("windowsSha" if target.endswith("-sha") else "windowsBaseline")
                     if target.startswith("windows-") else "unix" if index != 2 else None)
        require(binding["entries"] == [NAME] and binding["theorems"] == {NAME: CLAIMS[index]}
                and binding["statement_modules"] == {NAME: f"lean/Proofs/Ed25519Verify/{MODULES[index]}.lean"}
                and binding.get("link_profile") == placement, f"{target}: verifier binding differs")
    section = (root / "docs/reference/ed25519.md").read_text().split(f"## Function `{NAME}`\n")[1].split("\n## ", 1)[0]
    for title in ("Arguments", "Returns", "Caller must", "Function does", "Function never", "ABI", "Proofs"):
        require(section.count(f"### {title}\n") == 1, f"verifier contract is missing {title}")
    return scope


def replay_group(index):
    return (CLAIMS[index], SERIAL[index], *BRIDGE) if index == 2 else (CLAIMS[index], SERIAL[index])


def check_audit(output, *, replay):
    text = (output / "ed25519-verify-axioms.log").read_text()
    records = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", text, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    require(len(records) == len(CLAIMS + SUPPORTING) and set(dict(records)) == set(CLAIMS + SUPPORTING),
            "verifier axiom declarations differ")
    for name, raw in records:
        axioms = set(filter(None, raw.split(", ")))
        require(axioms <= allowed and (name not in CLAIMS or axioms == allowed), f"{name}: verifier axioms differ")
    require(f"SAIL CLAIM PASS {CLAIMS[2]}" in text.splitlines(), "verifier Sail audit is missing")
    require(not (output / "ed25519-verify-typed.log").read_bytes(), "verifier typed statement has diagnostics")
    if replay:
        for index, isa in enumerate(ISAS):
            group = replay_group(index)
            lines = (output / f"ed25519-verify-kernel-{isa}.log").read_text().splitlines()
            require(lines == [f"Replaying {len(group)} audited declarations and their dependencies in a fresh kernel",
                              *(f"KERNEL PASS {name}" for name in group)], f"{isa}: verifier kernel replay differs")


def check_native(output):
    text = (output / "ed25519-verify-production.log").read_text()
    profiles = re.split(r"^(linux-[\w-]+)$", text, flags=re.M)
    require(profiles[1::2] == list(LINUX), "verifier native profiles differ")
    for profile, result in zip(LINUX, profiles[2::2], strict=True):
        stack = 1840 if "x86_64" in profile else 1920 if "arm64" in profile else 2000
        wanted = {
            "PASS ed25519-rfc8032.bin: 15 cases", "PASS ed25519-generated.bin: 1429 cases",
            "PASS ed25519-wycheproof.bin: 195 cases",
            f"PASS 4 direct verifier cases with two output patterns, stack {stack}/{stack} bytes",
            "PASS abi crypto_ed25519_verify: kept registers, stack pointer and flags",
        }
        require(wanted <= set(result.splitlines()), f"{profile}: verifier ABI or production vectors differ")
    vectors = (output / "ed25519-verify-reference-vectors.log").read_text().splitlines()
    expected = ("ed25519-rfc8032.bin: 5", "ed25519-generated.bin: 1125", "ed25519-wycheproof.bin: 195")
    require(len(vectors) == len(expected) and all(line.endswith(f"{record} Ed25519 verification vectors passed")
            for line, record in zip(vectors, expected)), "verifier reference vector counts differ")
    mutations = (output / "ed25519-verify-mutations.log").read_text().splitlines()
    require(bool(mutations) and mutations[-1] == "OK"
            and sum(line.startswith("Ran 4 tests in ") for line in mutations) == 1,
            "verifier linked mutation evidence differs")


def bridge_checks(root):
    return {
        "reference_vector_counts": [5, 1125, 195],
        "linked_mutation_count": 4,
        "rfc8032": registration(root)["reference"],
        "rfc8032_bridge_axiom_audit": sorted(BRIDGE),
        "rfc8032_bridge_kernel_replay": "fresh kernel; successful exit",
        "serial_claims": list(SERIAL),
        "rv64_sail_audit": CLAIMS[2],
        "native_profiles": list(LINUX),
    }


def run_audit(root, output, expected, *, replay):
    output.mkdir(parents=True, exist_ok=True)
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    target = 262144 * 1024
    if soft != resource.RLIM_INFINITY and soft < target:
        resource.setrlimit(resource.RLIMIT_STACK, (target, hard))

    def run(kind, *args):
        path = output / f"ed25519-verify-{kind}.log"
        with path.open("wb") as log:
            result = subprocess.run(args, cwd=root, stdout=log, stderr=subprocess.STDOUT)
        if result.returncode:
            tail = path.read_text(errors="replace").splitlines()[-28:]
            raise RuntimeError(f"Ed25519 verifier {kind} failed\n" + "\n".join(tail))

    lean = ("lake", "env", "lean", "--tstack=400000")
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
            run("submodules", "git", "submodule", "update", "--init", "--recursive")
        if not (root / ".lake/packages/mathlib").is_dir():
            run("mathlib", "lake", "exe", "cache", "get")
        from check_lean_dependencies import check
        (output / "ed25519-verify-dependencies.json").write_text(json.dumps(check(root), indent=2) + "\n")
        run("build", "lake", "build", "+Proofs.Ed25519Verify:olean", "+Proofs.SailClaimAudit:olean")
        for image, prefix in (("ed25519-verify-entry", "Proofs.Ed25519Verify.Generated"),
                              ("ed25519-verify-decoder-power", "Proofs.RISCV64.Generated")):
            run(image, sys.executable, "-I", RUNNER / "generate_riscv64_sail_decode.py",
                "--output", "lean", "--module-prefix", prefix, "--image", image, "--check")
    run("typed", *lean, expected)
    run("axioms", *lean, RUNNER / "lean/CheckEd25519Verify.lean")
    if replay:
        def replay_one(index):
            run(f"kernel-{ISAS[index]}", *lean, "--run", RUNNER / "lean/ReplayEqual.lean",
                f"Proofs.Ed25519Verify.{MODULES[index]}", *replay_group(index))

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay_one, range(len(ISAS))))
    check_audit(output, replay=replay)


def fresh_audit(root, expected, *, replay):
    with TemporaryDirectory(prefix="ed25519-verify-audit-") as scratch:
        output = Path(scratch)
        source = output / "ExpectedEd25519Verify.lean"
        source.write_text(expected, encoding="utf-8")
        run_audit(root, output, source, replay=replay)


if __name__ == "__main__":
    sys.path.insert(0, str(RUNNER))
    run_audit(ROOT, ROOT / "build/verification", ROOT / EXPECTED, replay=True)

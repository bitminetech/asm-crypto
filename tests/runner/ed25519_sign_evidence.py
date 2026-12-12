#!/usr/bin/env python3
"""Check the Ed25519 signing statements, kernel replays and native tests."""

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
OUTPUT = ROOT / "build/verification"
NAME = "crypto_ed25519_sign"
ISAS = ("ARM64", "X86_64", "RISCV64")
MODULES = ("ARM64Equal", "X86Qualified", "RISCV64Qualified")
CLAIMS = tuple(f"Crypto.Ed25519.Sign.{isa}.ed25519_sign.equal" for isa in ISAS)
BRIDGE = tuple(f"Crypto.Ed25519.Sign.{name}" for name in ("signature_composition", "multiply", "point_encoding"))
EXPECTED = "tests/runner/lean/ExpectedEd25519Sign.lean"
AUDIT = "tests/runner/lean/CheckEd25519Sign.lean"
SCOPE = "lean/verification-scope.json"
LINUX = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
RUNTIME = ("ed25519-rfc8032.bin: 15", "ed25519-wycheproof.bin: 195", "ed25519-generated.bin: 1429")
BINDS = ("ARM64", "X86", "RISCV64")
PINS = (
    "ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3",
    "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
    "24168b5eb7ed5064adc2e5b028c88eab796b14fe",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def registration(root):
    scope = json.loads((root / SCOPE).read_bytes())["ed25519_sign_equal"]
    reference = scope["reference"]
    require(tuple(reference[key] for key in ("rfc_text_sha256", "ethereum_ethlib_commit", "ethlib_commit"))
            == PINS and reference["entry"] == "Crypto.Reference.Ed25519SignRFC.reference",
            "signer RFC or upstream pin differs")
    require(scope["expected_statement"] == EXPECTED
            and scope["expected_manifest_variable"] == "ED25519_SIGN_EXPECTED_MANIFEST_B64"
            and scope["expected_manifest_sha256_variable"] == "ED25519_SIGN_EXPECTED_MANIFEST_SHA256",
            "signer statement registration differs")
    targets = scope["targets"]
    expected_profiles = {
        f"{os}-{isa}{suffix}" for os in ("linux", "windows", "macos")
        for isa in ("arm64", "x86_64") for suffix in ("", "-sha")
    } | {"linux-riscv64"}
    require(set(targets) == expected_profiles, "signer must register all thirteen profiles")
    require(targets["linux-riscv64"].get("compressed_return_fetch_suffix_hex") == "1300",
            "signer RV64 continuation differs")
    for target, binding in targets.items():
        idx = next(i for i, isa in enumerate(ISAS) if isa.lower() in target)
        placement = (("windowsSha" if target.endswith("-sha") else "windowsBaseline")
                     if target.startswith("windows-") else "unix" if idx != 2 else None)
        require(binding["entries"] == [NAME] and binding["theorems"] == {NAME: CLAIMS[idx]}
                and binding["statement_modules"] == {NAME: f"lean/Proofs/Ed25519Sign/{MODULES[idx]}.lean"}
                and binding.get("link_profile") == placement, f"{target}: signer theorem or placement differs")
    section = (root / "docs/reference/ed25519.md").read_text().split(f"## Function `{NAME}`\n")[1].split("\n## ", 1)[0]
    for heading in ("Arguments", "Returns", "Caller must", "Function does", "Function never", "ABI", "Proofs"):
        require(section.count(f"### {heading}\n") == 1, f"signer contract is missing {heading}")
    return scope


def check_audit(output, *, replay):
    text = (output / "ed25519-sign-axioms.log").read_text()
    records = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", text, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    require(len(records) == 6 and set(dict(records)) == set(CLAIMS + BRIDGE), "signer axiom declarations differ")
    for name, raw in records:
        axioms = set(filter(None, raw.split(", ")))
        require(axioms <= allowed and (name not in CLAIMS or axioms == allowed), f"{name}: signer axioms differ")
    for kind, name in (("FPCR", CLAIMS[0]), ("SAIL", CLAIMS[2])):
        require(f"{kind} CLAIM PASS {name}" in text.splitlines(), f"signer {kind} positive audit is missing")
    require(not (output / "ed25519-sign-typed.log").read_bytes(), "signer statement elaboration diagnostics")
    if not replay:
        return
    for isa, claim in zip(ISAS, CLAIMS):
        lines = (output / f"ed25519-sign-kernel-{isa}.log").read_text().splitlines()
        group = [claim, *BRIDGE] if isa == "RISCV64" else [claim]
        require(lines == [f"Replaying {len(group)} audited declarations and their dependencies in a fresh kernel",
                          *(f"KERNEL PASS {name}" for name in group)],
                f"{isa}: signer kernel attestation differs")


def check_native(output):
    text = (output / "ed25519-sign-production.log").read_text()
    chunks = re.split(r"^(linux-[\w-]+)$", text, flags=re.M)
    require(chunks[1::2] == list(LINUX), "signer production profiles differ")
    for lines in chunks[2::2]:
        wanted = {f"PASS {name} cases" for name in RUNTIME}
        wanted.add("PASS abi crypto_ed25519_sign: kept registers, stack pointer and flags")
        require(wanted <= set(lines.splitlines()), "signer ABI guard or production vectors failed")
    vectors = (output / "ed25519-sign-reference-vectors.log").read_text().splitlines()
    expected = ("ed25519-rfc8032.bin: 5 Ed25519 signing vectors passed",
                "ed25519-generated.bin: 152 Ed25519 signing vectors passed")
    require(len(vectors) == len(expected) and all(line.endswith(want) for line, want in zip(vectors, expected)),
            "signer RFC reference vector evidence differs")
    mutations = (output / "ed25519-sign-mutations.log").read_text().splitlines()
    require(bool(mutations) and mutations[-1] == "OK"
            and sum(line.startswith("Ran 4 tests in ") for line in mutations) == 1,
            "signer linked mutation evidence differs")



def bridge_checks(root):
    return {
        "reference_vector_counts": [5, 152],
        "linked_mutation_count": 4,
        "rfc8032": registration(root)["reference"],
        "rfc8032_bridge_axiom_audit": sorted(BRIDGE),
        "rfc8032_bridge_kernel_replay": "fresh kernel; successful exit",
        "arm64_fpcr_audit": CLAIMS[0],
        "rv64_sail_audit": CLAIMS[2],
        "native_profiles": list(LINUX),
    }


def run_audit(root, output, expected, *, replay):
    output.mkdir(parents=True, exist_ok=True)
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 262144 * 1024
    if soft != resource.RLIM_INFINITY and soft < stack:
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))

    def run(kind, *args):
        path = output / f"ed25519-sign-{kind}.log"
        with path.open("wb") as log:
            result = subprocess.run(args, cwd=root, stdout=log, stderr=subprocess.STDOUT)
        if result.returncode:
            tail = path.read_text(errors="replace").splitlines()[-24:]
            raise RuntimeError(f"Ed25519 signing {kind} failed\n" + "\n".join(tail))

    lean = ("lake", "env", "lean", "--tstack=400000")
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
            run("submodules", "git", "submodule", "update", "--init", "--recursive")
        if not (root / ".lake/packages/mathlib").is_dir():
            run("mathlib", "lake", "exe", "cache", "get")
        from check_lean_dependencies import check as check_dependencies
        dependencies = check_dependencies(root)
        (output / "ed25519-sign-dependencies.json").write_text(json.dumps(dependencies, indent=2) + "\n")
        run("build", "lake", "build", "+Proofs.Ed25519Sign:olean", "+Proofs.SailClaimAudit:olean")
        run("sail-decode", sys.executable, "-I", RUNNER / "generate_riscv64_sail_decode.py",
            "--output", "lean", "--module-prefix", "Proofs.Ed25519Sign.Generated",
            "--image", "ed25519-sign-entry", "--check")
    run("typed", *lean, expected)
    run("axioms", *lean, RUNNER / "lean/CheckEd25519Sign.lean")
    for isa in BINDS:
        source = RUNNER / f"lean/Ed25519Sign{isa}Linked.lean"
        emitted = subprocess.check_output([*lean, "--run", source], cwd=root)
        require(json.loads(emitted) == json.loads(source.with_suffix(".json").read_bytes()),
                f"{isa}: linked bytes differ from the Lean model export")
    if replay:
        def replay_group(group):
            isa, module, claim = group
            declarations = (claim, *BRIDGE) if isa == "RISCV64" else (claim,)
            run(f"kernel-{isa}", *lean, "--run", RUNNER / "lean/ReplayEqual.lean",
                f"Proofs.Ed25519Sign.{module}", *declarations)

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(replay_group, zip(ISAS, MODULES, CLAIMS)))
    check_audit(output, replay=replay)


def fresh_audit(root, expected, *, replay):
    with TemporaryDirectory(prefix="ed25519-sign-audit-") as scratch:
        output = Path(scratch)
        source = output / "ExpectedEd25519Sign.lean"
        source.write_text(expected, encoding="utf-8")
        run_audit(root, output, source, replay=replay)


if __name__ == "__main__":
    sys.path.insert(0, str(RUNNER))
    run_audit(ROOT, OUTPUT, ROOT / EXPECTED, replay=True)

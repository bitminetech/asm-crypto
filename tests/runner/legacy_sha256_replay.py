"""Reuse the legacy SHA-256 kernel replay only with protected proof evidence."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_replay_evidence as replay
from proof_replay_inputs import Ineligible, source_identity

PROOF = "legacy-sha256"
FRESH = "fresh kernel; successful exit"
REUSED = "verified earlier kernel replay; identical Lean inputs"
ORIGIN = "ASM_CRYPTO_LEGACY_SHA_REPLAY"
MODULES = ("Proofs", "Reference", "Proofs.RISCV64", "Proofs.SailClaimAudit")
FILES = (
    "tests/runner/check_supporting_proofs.sh",
    "tests/runner/check_riscv64_supporting_proofs.sh",
    "tests/runner/lean/CheckProofs.lean",
    "tests/runner/lean/CheckRISCV64.lean",
    "tests/runner/lean/ARM64ModelCheck.lean",
    "tests/runner/lean/SHA256Vectors.lean",
    "tests/runner/test_reference_vectors.py",
    "tests/runner/test_proof_audit.py",
    "tests/runner/legacy_sha256_replay.py",
)
GATES = {
    "Proofs": "build/verification/axioms.log",
    "Proofs.RISCV64": "build/verification/riscv64-axioms.log",
}
RECEIPTS = {
    "checked-equal.json": ("arm64", "Crypto.ARM64.sha256.equal"),
    "checked-equal-x86_64.json": ("x86_64", "Crypto.X86_64.sha256.equal"),
    "checked-equal-riscv64.json": ("riscv64", "Crypto.RISCV64.modeled_baseline"),
}


def identity(root):
    from prepare_arm64_equal_review import EXPECTED as arm
    from prepare_arm64_equal_review import source_digest
    from prepare_x86_64_equal_review import EXPECTED as x86
    from prepare_riscv64_equal_review import EXPECTED as rv

    workflow = (root / ".github/workflows/ci.yml").read_text()
    job = re.search(r"^  supporting-proofs:\n.*?(?=^  [\w-]+:|\Z)", workflow, re.M | re.S)
    if job is None:
        raise Ineligible("missing supporting-proofs producer job")
    scope = json.loads((root / "lean/verification-scope.json").read_bytes())
    return replay.sha(replay.canonical({
        "source": source_identity(root, MODULES, FILES),
        "legacy_job": replay.sha(job[0].encode()),
        "standard": scope["standard"],
        "requirements": source_digest(root, root / "docs/reference/sha-256.md"),
        "expected_statements": [arm, x86, rv],
    }))


def load_index(build):
    external = os.environ.get("VERIFIED_REPLAY_INDEX")
    path = Path(external) if external is not None else build / replay.BASELINE
    return json.loads(path.read_bytes())


def replay_fields(root, evidence, build):
    """Check either a recorded fresh run or an authenticated matching origin."""
    status = evidence.get("kernel_replay")
    origin = evidence.get("replay_origin")
    if status == FRESH and "replay_origin" not in evidence:
        return {"kernel_replay": FRESH}
    if status != REUSED or origin is None:
        raise ValueError("fresh kernel replay or matching protected legacy SHA-256 evidence is required")
    try:
        replay.verify(origin, PROOF, identity(root), load_index(build))
    except (KeyError, OSError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        raise ValueError("legacy SHA-256 replay origin did not validate") from error
    return {"kernel_replay": REUSED, "replay_origin": origin}


def replay_status(root):
    path = os.environ.get(ORIGIN)
    if not path:
        return {"kernel_replay": FRESH}
    return replay_fields(root, {
        "kernel_replay": REUSED,
        "replay_origin": json.loads(Path(path).read_bytes()),
    }, root / "build")


def run(root, module):
    gate = GATES[module]
    status = replay_status(root)
    if status["kernel_replay"] == REUSED:
        print(f"{module}: reused protected verifier run {status['replay_origin']['run_id']}")
        return
    subprocess.run(
        [sys.executable, "-I", "tests/runner/replay_audited_proofs.py", module, gate],
        cwd=root,
        check=True,
    )


def probe(root, output):
    output.unlink(missing_ok=True)
    try:
        record = replay.lookup(load_index(root / "build"), PROOF, identity(root))
    except (KeyError, OSError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        print(f"No reusable legacy SHA-256 replay: {error}")
        return
    if record is not None:
        output.write_bytes(replay.canonical(record))


def issue(root, checked, output):
    """Issue a record only after the protected workflow prepared all three receipts."""
    commit = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    statuses = []
    for filename, (isa, theorem) in RECEIPTS.items():
        receipt = json.loads((checked / filename).read_bytes())
        if (receipt.get("isa") != isa or receipt.get("theorem") != theorem or
                receipt.get("git_commit") != commit or receipt.get("checked") is not True or
                receipt.get("function") != "crypto_sha256" or
                receipt.get("statement_comparison") != "passed" or
                receipt.get("supporting_checks") != "passed"):
            raise ValueError(f"{filename} lacks the checked legacy SHA-256 claim")
        statuses.append(replay_fields(root, receipt, root / "build"))
    if not all(status == statuses[0] for status in statuses[1:]):
        raise ValueError("legacy SHA-256 certificates do not share the recorded replay")
    try:
        key = identity(root)
    except Ineligible as error:
        print(f"No legacy SHA-256 replay record issued: {error}")
        return
    replay.issue(root, PROOF, key, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    probe_cmd = commands.add_parser("probe")
    probe_cmd.add_argument("output", type=Path)
    gate = commands.add_parser("run")
    gate.add_argument("module", choices=GATES)
    vectors = commands.add_parser("vectors")
    vectors.add_argument("directory", type=Path)
    publish = commands.add_parser("issue")
    publish.add_argument("candidate", type=Path)
    publish.add_argument("checked", type=Path)
    publish.add_argument("output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    if args.action == "issue":
        issue(args.candidate.resolve(), args.checked, args.output)
    elif args.action == "probe":
        probe(root, args.output)
    elif args.action == "vectors":
        from test_reference_vectors import check_official

        replay_status(root)
        check_official(args.directory)
    else:
        run(root, args.module)


if __name__ == "__main__":
    main()

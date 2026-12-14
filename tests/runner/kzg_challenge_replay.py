"""Run a separate fresh kernel for each registered challenge ISA."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys


def replay(root, suite, audit, output, stem="KzgChallenge"):
    names = re.findall(r"^AXIOMS PASS ([\w.]+):", audit.read_text(), re.MULTILINE)
    roots = {
        "ARMEqual": "Crypto.Kzg.Challenge.ARM64.kzg_challenge.equal",
        "X86Equal": "Crypto.Kzg.Challenge.X86_64.kzg_challenge.equal",
        "RISCVEqual": "Crypto.Kzg.Challenge.RISCV64.kzg_challenge.equal",
    }
    if sorted(names) != sorted(roots.values()) or stem != "KzgChallenge":
        raise ValueError("Expected exactly one KZG challenge root per ISA")

    def run(pair):
        module, claim = pair
        result = subprocess.run(
            ["lake", "env", "lean", "--trust=0", "--tstack=400000", "--run", suite / "ReplayEqual.lean",
             f"Proofs.{stem}.{module}", claim], cwd=root, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, check=True)
        if result.stdout.splitlines() != [
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {claim}"
        ]:
            raise ValueError(f"Unexpected fresh replay output for {claim}")
        return result.stdout

    # Small hosted runners can retain the single-process memory bound.
    workers = min(3, int(os.environ.get("KZG_REPLAY_JOBS", "1")))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        output.writelines(pool.map(run, roots.items()))


if __name__ == "__main__":
    replay(Path.cwd(), Path(__file__).resolve().parent / "lean", Path(sys.argv[1]), sys.stdout)

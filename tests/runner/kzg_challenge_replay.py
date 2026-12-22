"""Run a separate fresh kernel for each registered challenge ISA."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys


def replay(root, suite, audit, output, stem="KzgChallenge"):
    names = re.findall(r"^AXIOMS PASS ([\w.]+):", audit.read_text(), re.MULTILINE)
    namespace, function = {
        "KzgChallenge": ("Challenge", "kzg_challenge"),
        "KzgCellChallenge": ("CellChallenge", "kzg_cell_challenge"),
    }[stem]
    roots = {module: f"Crypto.Kzg.{namespace}.{isa}.{function}.equal"
             for module, isa in (("ARMEqual", "ARM64"), ("X86Equal", "X86_64"), ("RISCVEqual", "RISCV64"))}
    if sorted(names) != sorted(roots.values()):
        raise ValueError("Expected exactly one KZG challenge root per ISA")

    def run(pair):
        module, claim = pair
        result = subprocess.run(
            ["lake", "env", "lean", "--trust=0", "--tstack=400000", "--run", suite / "ReplayEqual.lean",
             f"Proofs.{stem}.{module}", claim], cwd=root, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            sys.stderr.write(result.stdout)
            result.check_returncode()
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
    replay(Path.cwd(), Path(__file__).resolve().parent / "lean", Path(sys.argv[1]), sys.stdout,
           sys.argv[2] if len(sys.argv) > 2 else "KzgChallenge")

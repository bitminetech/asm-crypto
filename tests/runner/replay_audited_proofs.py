#!/usr/bin/env python3
"""Replay the declarations named by a successful Lean axiom audit."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import sys
from pathlib import Path
import re
import subprocess


PASS = re.compile(r"\bAXIOMS PASS ([\w.']+):")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", help="compiled module containing the audited declarations")
    parser.add_argument("audits", nargs="+", type=Path)
    parser.add_argument("--isa-module", nargs=2, action="append", metavar=("ISA", "MODULE"),
                        help="replay this ISA in a separate process to bound memory use")
    parser.add_argument("--lean-thread-stack-kb", type=int,
                        help="override Lean's worker thread stack size for fresh replay")
    args = parser.parse_args()
    names = set()
    for audit in args.audits:
        audited = PASS.findall(audit.read_text())
        if not audited:
            parser.error(f"no declarations passed the axiom audit in {audit}")
        names.update(audited)
    runs = [(args.module, names)]
    if args.isa_module:
        runs = [(module, {name for name in names if isa in name.split(".")})
                for isa, module in args.isa_module]
        assigned = set().union(*(claims for _, claims in runs))
        if assigned != names or sum(len(claims) for _, claims in runs) != len(names):
            parser.error("each audited declaration must belong to exactly one ISA replay")
    lean_options = []
    if args.lean_thread_stack_kb is not None:
        lean_options.append(f"--tstack={args.lean_thread_stack_kb}")
    def replay(run):
        module, claims = run
        return subprocess.run(
            ["lake", "env", "lean", *lean_options, "--run", "tests/runner/lean/ReplayEqual.lean", module, *sorted(claims)],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        ).stdout

    workers = max(1, min(3, len(runs), int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "2"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        try:
            for data in pool.map(replay, runs):
                sys.stdout.buffer.write(data)
        except subprocess.CalledProcessError as error:
            sys.stderr.buffer.write(error.stdout)
            raise


if __name__ == "__main__":
    main()

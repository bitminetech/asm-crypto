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
KERNEL_PASS = re.compile(r"^KERNEL PASS ([\w.']+)$", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", help="compiled module containing the audited declarations")
    parser.add_argument("audits", nargs="+", type=Path)
    parser.add_argument("--isa-module", nargs=2, action="append", metavar=("ISA", "MODULE"),
                        help="replay this ISA in a separate process to bound memory use")
    parser.add_argument("--extra-isa-claim", nargs=3, action="append", metavar=("ISA", "MODULE", "CLAIM"),
                        help="replay an additional claim inside the given ISA's empty-kernel process")
    parser.add_argument("--extra-output", type=Path,
                        help="write KERNEL PASS lines for --extra-isa-claim to this file")
    parser.add_argument("--only-isa", choices=("ARM64", "X86_64", "RISCV64"),
                        help="replay only the selected ISA after validating the full ISA partition")
    parser.add_argument("--lean-thread-stack-kb", type=int,
                        help="override Lean's worker thread stack size for fresh replay")
    args = parser.parse_args()
    names = set()
    for audit in args.audits:
        audited = PASS.findall(audit.read_text())
        if not audited:
            parser.error(f"no declarations passed the axiom audit in {audit}")
        names.update(audited)
    runs = [(None, args.module, sorted(names), [])]
    if args.isa_module:
        runs = [(isa, module, sorted({name for name in names if isa in name.split(".")}), [])
                for isa, module in args.isa_module]
        assigned = set().union(*(claims for _, _, claims, _ in runs))
        if assigned != names or sum(len(claims) for _, _, claims, _ in runs) != len(names):
            parser.error("each audited declaration must belong to exactly one ISA replay")
    extra_order = []
    if args.extra_isa_claim:
        if not args.isa_module:
            parser.error("--extra-isa-claim requires --isa-module")
        by_isa = {isa: idx for idx, (isa, _, _, _) in enumerate(runs)}
        for isa, mod, claim in args.extra_isa_claim:
            if isa not in by_isa:
                parser.error(f"unknown ISA {isa!r} for --extra-isa-claim")
            idx = by_isa[isa]
            r_isa, r_mod, r_claims, r_extra = runs[idx]
            mods = r_mod.split("+")
            if mod not in mods:
                mods.append(mod)
            r_mod = "+".join(mods)
            if claim not in r_extra:
                r_extra.append(claim)
            runs[idx] = (r_isa, r_mod, r_claims, r_extra)
            if claim not in extra_order:
                extra_order.append(claim)
    if args.only_isa:
        if not args.isa_module:
            parser.error("--only-isa requires --isa-module")
        runs = [r for r in runs if r[0] == args.only_isa]
        if not runs:
            parser.error(f"no replay configured for ISA {args.only_isa!r}")
        selected_extras = {c for _, _, _, extra in runs for c in extra}
        extra_order = [c for c in extra_order if c in selected_extras]

    precomputed = os.getenv("ASM_CRYPTO_PRECOMPUTED_REPLAY_DIR")
    if precomputed and not args.only_isa and args.isa_module:
        pre_dir = Path(precomputed)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        extra_seen = set()
        for r_isa, _, claims, extra_claims in runs:
            isa_dir = pre_dir / r_isa
            commit_file = isa_dir / "commit"
            if not commit_file.is_file() or commit_file.read_text(encoding="utf-8").strip() != head:
                raise SystemExit(f"missing or mismatched commit for precomputed {r_isa} replay")
            raw = (isa_dir / "kernel.log").read_bytes()
            replayed = KERNEL_PASS.findall(raw.decode("utf-8", errors="replace"))
            if len(replayed) != len(claims) or set(replayed) != set(claims):
                raise SystemExit(f"precomputed {r_isa} replay declarations differ from audited set")
            sys.stdout.buffer.write(raw)
            if extra_claims:
                eraw = (isa_dir / "fpcr-kernel.log").read_text(encoding="utf-8")
                ereplayed = KERNEL_PASS.findall(eraw)
                if ereplayed != extra_claims:
                    raise SystemExit(f"precomputed {r_isa} extra replay declarations differ")
                extra_seen.update(ereplayed)
        if args.extra_output:
            if extra_seen != set(extra_order):
                raise SystemExit(f"missing extra replayed declarations: {sorted(set(extra_order) - extra_seen)}")
            args.extra_output.write_text("".join(f"KERNEL PASS {c}\n" for c in extra_order), encoding="utf-8")
        return

    lean_options = []
    if args.lean_thread_stack_kb is not None:
        lean_options.append(f"--tstack={args.lean_thread_stack_kb}")

    def replay(run):
        _, module, claims, extra_claims = run
        all_claims = claims + [c for c in extra_claims if c not in claims]
        return (
            set(extra_claims),
            subprocess.run(
                ["lake", "env", "lean", *lean_options, "--run", "tests/runner/lean/ReplayEqual.lean", module, *all_claims],
                check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            ).stdout,
        )

    default_jobs = 1
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:") and int(line.split()[1]) >= 40 * 1024 * 1024:
                default_jobs = 2
                break
    except OSError:
        pass
    workers = max(1, min(3, len(runs), int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", str(default_jobs)))))
    extra_seen = set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        try:
            for extra_set, data in pool.map(replay, runs):
                if args.extra_output and extra_set:
                    for raw_line in data.splitlines(keepends=True):
                        line = raw_line.decode("utf-8", errors="replace").strip()
                        if line.startswith("KERNEL PASS "):
                            decl = line.split("KERNEL PASS ", 1)[1].strip()
                            if decl in extra_set:
                                extra_seen.add(decl)
                                if decl not in names:
                                    continue
                        sys.stdout.buffer.write(raw_line)
                else:
                    sys.stdout.buffer.write(data)
        except subprocess.CalledProcessError as error:
            sys.stderr.buffer.write(error.stdout)
            raise
    if args.extra_output and (extra_order or not args.only_isa):
        if extra_seen != set(extra_order):
            raise SystemExit(f"missing extra replayed declarations: {sorted(set(extra_order) - extra_seen)}")
        args.extra_output.write_text("".join(f"KERNEL PASS {c}\n" for c in extra_order), encoding="utf-8")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Restore imported model builds from an independently verified producer."""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_equal_bootstrap import successful_ci_jobs, validate_ci_run
import proof_replay_evidence as replay


INPUTS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", ".gitmodules",
          "lean/Imports", "lean/Models/SailPlatform")
ARCHIVE = "imported-models.tar.zst"


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args])


def identity(root, commit):
    return replay.sha(git(root, "ls-tree", "-rz", commit, "--", *INPUTS))


def producer_run(repository, commit, branch):
    workflow = replay.github_api(repository, "actions/workflows/ci.yml")
    runs = replay.github_api(repository, f"actions/workflows/ci.yml/runs?head_sha={commit}&status=completed&per_page=10")
    for run in runs["workflow_runs"]:
        if (run.get("event") != "push" or run.get("head_branch") != branch
                or run.get("conclusion") not in ("success", "failure")):
            continue
        _, run_id = validate_ci_run(run, workflow, repository, commit, partial_branch=branch)
        if run["conclusion"] == "failure" and "lean-dependencies" not in successful_ci_jobs(repository, run_id):
            continue
        artifacts = replay.github_api(repository, f"actions/runs/{run_id}/artifacts?name=lean-dependencies")
        if any(item.get("name") == "lean-dependencies" and not item.get("expired", True)
               for item in artifacts["artifacts"]):
            return run_id
    return None


def seed(root, output):
    repository, _, branch = replay.context()
    baseline = replay.select_index()
    if not baseline:
        return
    # Older receipts can fill gaps in a partial run without choosing its imported models.
    commits = {record["commit"] for record in baseline["proofs"].values()
               if record["run_id"] == baseline["run_id"]}
    if len(commits) != 1:
        return
    previous, = commits
    current = git(root, "rev-parse", "HEAD").decode().strip()
    if previous != current:
        subprocess.run(["git", "-C", root, "fetch", "--no-tags", "--depth=1", "origin", previous], check=True)
    if identity(root, current) != identity(root, previous):
        return
    run_id = producer_run(repository, previous, branch)
    if run_id is None:
        return
    with tempfile.TemporaryDirectory(prefix="prior-lean-models-") as directory:
        subprocess.run(["gh", "run", "download", str(run_id), "-R", repository,
                        "-n", "lean-dependencies", "-D", directory], check=True)
        original = Path(directory)
        archive = original / ARCHIVE
        if (original / "commit").read_text().strip() != previous or archive.is_symlink() or not archive.is_file():
            raise ValueError("prior model archive differs from its verified producer")
        output.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(archive, output / ARCHIVE)
        (output / "commit").write_text(current + "\n")
        (output / "verified-origin.json").write_bytes(replay.canonical({
            "producer": run_id,
            "verified_run": baseline["run_id"],
            "source_commit": previous,
        }))
    print(f"Reused imported Lean models from verified producer run {run_id}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        seed(Path.cwd(), args.output)
    except (KeyError, OSError, TypeError, ValueError, subprocess.CalledProcessError) as err:
        for file in (ARCHIVE, "commit", "verified-origin.json"):
            (args.output / file).unlink(missing_ok=True)
        print(f"No reusable imported model archive: {err}")


if __name__ == "__main__":
    main()

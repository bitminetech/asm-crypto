#!/usr/bin/env python3
"""Reject unpinned or modified imported Lean sources before checking proofs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def check(root, *, check_package_checkouts=True):
    # The external receipt bootstrap loads this module without running the
    # checkout's dependency checks or importing its platform helper.
    import prepare_riscv64_sail_profile as sail

    manifest = json.loads((root / "lake-manifest.json").read_text())
    report = []
    for package in manifest["packages"]:
        if package["type"] != "git" or not re.fullmatch("[0-9a-f]{40}", package["rev"]):
            raise ValueError("every imported dependency must have an exact Git pin")
        name = package["name"].strip("«»")
        if check_package_checkouts:
            directory = root / manifest["packagesDir"] / name
            if git(directory, "rev-parse", "HEAD") != package["rev"]:
                raise ValueError(name + ": dependency revision differs from pin")
            if git(directory, "status", "--porcelain", "--untracked-files=all"):
                raise ValueError(name + ": imported dependency was modified")
        report.append({"name": name, "commit": package["rev"], "url": package["url"]})
    reference = json.loads((root / "lean/verification-scope.json").read_text())["reference"]
    if reference["commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8":
        raise ValueError("EthLib reference changed: review and register a new obligation")
    directory = root / "lean/Imports/ethlib"
    entries = list(directory.rglob("*"))
    if any(entry.is_symlink() for entry in [directory, *entries]):
        raise ValueError("symbolic links in the imported EthLib closure are not permitted")
    files = {entry.relative_to(directory).as_posix(): hashlib.sha256(entry.read_bytes()).hexdigest()
             for entry in entries if entry.is_file()}
    if files != reference["files_sha256"]:
        raise ValueError("imported EthLib source closure differs from the pin")
    report.append({"name": "EthLib", "commit": reference["commit"],
                   "url": reference["repository"], "path": reference["path"],
                   "files_sha256": files})
    model_path = "lean/Imports/arm64"
    model_pin = "b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b"
    model = root / model_path
    if not (model / ".git").exists():
        raise ValueError("initialize the pinned ARM64 model: git submodule update --init")
    if git(root, "ls-files", "--stage", "--", model_path).split()[:2] != ["160000", model_pin]:
        raise ValueError("ARM64 model gitlink differs from configured upstream source pin")
    if git(model, "rev-parse", "HEAD") != model_pin or git(model, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("ARM64 model source revision changed or checkout was modified")
    report.append({"name": "arm64-model", "commit": model_pin,
                   "url": "https://github.com/google-deepmind/code-verification",
                   "path": model_path, "scope": "unchanged ISA/Syscalls source closure; no upstream proof tactics"})
    scope = json.loads((root / "lean/verification-scope.json").read_text())["riscv64_isa_model"]
    if scope["repository"] != sail.REPOSITORY or scope["commit"] != sail.REVISION:
        raise ValueError("RISC-V model metadata differs from the pinned upstream source")
    model = root / sail.IMPORT
    sail.model_pin(root)
    if not (model / ".git").exists() or git(model, "rev-parse", "HEAD") != sail.REVISION:
        raise ValueError("initialize the pinned RISC-V Sail model with git submodule update --init")
    if git(model, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("RISC-V Sail source has local modifications")
    sail.check_platform(root)
    report.append({"name": "sail-riscv-lean", "commit": sail.REVISION,
                   "url": sail.REPOSITORY, "path": str(sail.IMPORT),
                   "platform_module": str(sail.PLATFORM)})
    return report


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    root = Path(__file__).resolve().parents[2]
    print(json.dumps(check(root), indent=2))

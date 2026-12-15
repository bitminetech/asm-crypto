"""Content identity for the Lean side of a proof job.

The trusted verifier computes this over the checked-out candidate. Native
artifacts have their own current-build checks and are outside this identity.
Unsupported import syntax or inputs make the job ineligible for reuse.
"""

from collections import deque
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOTS = ("lean", "lean/Reference/ethlib429", "lean/Imports/ethlib", "lean/Imports/ethlib-sha512", "lean/Models/SailPlatform")
EXTERNAL = frozenset(("Init", "Lean", "Std", "Lake", "LeanChecker", "Mathlib", "Batteries", "Aesop",
                      "Qq", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli", "Sail", "X86",
                      "Arm64", "LeanRV64D"))
TOOLCHAIN_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", ".gitmodules",
                   "tests/runner/lean/ReplayEqual.lean", "tests/runner/replay_audited_proofs.py",
                   "tests/runner/proof_replay_inputs.py",
                   ".github/actions/select-lean-replay/action.yml",
                   ".github/actions/restore-lean-dependencies/action.yml")
GITLINKS = ("lean/Imports/arm64", "lean/Imports/sail-riscv-lean")
NAME = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
END_OF_HEADER = re.compile(
    r"^(?:namespace\b|section\b|open\b|set_option\b|variable\b|universe\b|attribute\b|"
    r"(?:public |noncomputable )section\b|(?:private |public |protected |noncomputable |unsafe |partial )*"
    r"(?:def|abbrev|opaque|theorem|lemma|structure|inductive|instance|example|axiom|mutual)\b|"
    r"local\b|scoped\b|export\b|syntax\b|macro\b|elab\b|declare_syntax_cat\b|"
    r"run_cmd\b|#|@\[)"
)


class Ineligible(ValueError):
    """Inputs this cache key does not describe."""


def imports(text):
    """Recognize the project's one-import-per-line Lean header syntax."""
    depth = 0
    line = []
    i = 0
    while i <= len(text):
        if i == len(text) or text[i] == "\n":
            statement = "".join(line).strip()
            if statement and not depth:
                if statement in {"module", "prelude"}:
                    pass
                elif match := re.fullmatch(r"(?:(?:public|meta) )*import (\S+)", statement):
                    module = match[1]
                    if not NAME.fullmatch(module):
                        raise Ineligible(f"unsupported Lean module name {module!r}")
                    yield module
                elif END_OF_HEADER.match(statement):
                    return
                else:
                    raise Ineligible(f"unsupported Lean header line {statement!r}")
                line.clear()
            i += 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        else:
            line.append(text[i])
            i += 1
    if depth:
        raise Ineligible("unterminated Lean header comment")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_at(root, name):
    path = root / name
    if path.resolve() != path or not path.is_file():
        raise Ineligible(f"{name} is not a regular file in the checkout")
    return path


def gitlink(root, path):
    fields = subprocess.check_output(["git", "-C", root, "ls-tree", "HEAD", "--", path], text=True).split()
    if len(fields) != 4 or fields[:2] != ["160000", "commit"]:
        raise Ineligible(f"missing Git pin for {path}")
    return fields[2]


def module_source(root, module):
    if not NAME.fullmatch(module):
        raise Ineligible(f"invalid module name {module!r}")
    suffix = module.replace(".", "/") + ".lean"
    candidates = [f"{directory}/{suffix}" for directory in ROOTS
                  if (root / directory / suffix).exists() or (root / directory / suffix).is_symlink()]
    if len(candidates) > 1:
        raise Ineligible(f"ambiguous source for Lean module {module}")
    if candidates:
        return candidates[0]
    if module.split(".", 1)[0] not in EXTERNAL:
        raise Ineligible(f"no source or pinned package for Lean module {module}")
    return None


def source_identity(root, modules, inputs):
    """Hash transitive Lean imports, direct inputs, and exact external pins."""
    root = Path(root).resolve()
    files = {name: digest(file_at(root, name).read_bytes()) for name in TOOLCHAIN_FILES}
    external = {path: gitlink(root, path) for path in GITLINKS}
    todo = deque(module_source(root, module) for module in modules)
    todo.extend(inputs)
    while todo:
        name = todo.popleft()
        if name is None or name in files:
            continue
        data = file_at(root, name).read_bytes()
        files[name] = digest(data)
        if name.endswith(".lean"):
            try:
                todo.extend(module_source(root, module) for module in imports(data.decode("utf-8")))
            except Ineligible as err:
                raise Ineligible(f"{name}: {err}") from err
    value = {"schema": 1, "files": files, "gitlinks": external}
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())

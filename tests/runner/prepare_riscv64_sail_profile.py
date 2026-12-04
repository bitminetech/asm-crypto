#!/usr/bin/env python3
"""Prepare the pinned Sail RISC-V model with the scalar proof platform."""
import argparse
from pathlib import Path
import subprocess


REPOSITORY = "https://github.com/bitminetech/sail-riscv-lean"
REVISION = "4eacee5d3dc791a4bf4a20696ee5a147db922409"
PLATFORM_FILE = Path("LeanRV64D/RiscvExtras.lean")
ROOT = Path(__file__).resolve().parents[2]
IMPORT = Path("lean/Imports/sail-riscv-lean")
PLATFORM = Path("lean/Models/SailPlatform") / PLATFORM_FILE

# Only the externally supplied platform primitives are bound here. The ISA
# decoder and instruction bodies come from the pinned upstream tree.
# The proof profile admits scalar instructions over ordinary RAM. Terminal
# I/O and load-reserved are outside that profile and fail if reached.
PLATFORM_DEFINITIONS = {
    "axiom plat_term_write {α} : α → SailM Unit":
        "def plat_term_write {α} (_ : α) : SailM Unit := throw Error.Exit",
    "axiom plat_term_read : Unit → SailM String":
        "def plat_term_read (_ : Unit) : SailM String := throw Error.Exit",
    "axiom load_reservation : Arch.pa → Nat → SailM Unit":
        "def load_reservation (_ : Arch.pa) (_ : Nat) : SailM Unit := throw Error.Exit",
    "axiom match_reservation : Arch.pa → Bool":
        "def match_reservation (_ : Arch.pa) : Bool := false",
    "axiom cancel_reservation : Unit → SailM Unit":
        "def cancel_reservation (_ : Unit) : SailM Unit := throw Error.Exit",
    "axiom valid_reservation : Unit → Bool":
        "def valid_reservation (_ : Unit) : Bool := false",
    "axiom sys_enable_experimental_extensions : Unit → Bool":
        "def sys_enable_experimental_extensions (_ : Unit) : Bool := false",
}


def model_pin(root):
    entry = subprocess.check_output(
        ["git", "-C", str(root), "ls-files", "--stage", "--", str(IMPORT)], text=True
    ).split()
    if entry[:3] != ["160000", REVISION, "0"]:
        raise ValueError("RISC-V Sail model gitlink differs from the configured pin")
    return REVISION


def platform_source(root):
    text = (root / IMPORT / PLATFORM_FILE).read_text(encoding="utf-8")
    for declaration, definition in PLATFORM_DEFINITIONS.items():
        old = declaration + "\n"
        if text.count(old) != 1:
            raise ValueError(f"expected one pinned Sail declaration for {declaration}")
        text = text.replace(old, definition + "\n")
    return text


def check_platform(root):
    if (root / PLATFORM).read_text(encoding="utf-8") != platform_source(root):
        raise ValueError("Sail platform module differs from the pinned source and scalar platform bindings")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the checked-in platform module")
    if parser.parse_args().check:
        check_platform(ROOT)
    else:
        path = ROOT / PLATFORM
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(platform_source(ROOT), encoding="utf-8")


if __name__ == "__main__":
    main()

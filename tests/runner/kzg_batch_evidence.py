"""Check the reviewed KZG wrapper claims against the scope and evidence."""

import json
import re

from check_kzg_batch_linked_images import ENTRIES, ISAS


def check_scope(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())
    record = scope[proof.name.replace("-", "_") + "_equal"]
    leaf, _, calls = ENTRIES[proof.stem]
    reference = {
        "adapter": f"lean/Reference/{proof.stem}.lean",
        "upstream_entry": "EthLib.Cryptography.Kzg.verifyBlobKzgProofBatch",
        "upstream_file": "EthLib/Cryptography/Kzg/Core.lean",
        "ethlib_commit": "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
    }
    standard = {"commit": "0db3e07f58a9ba89c5b6a46925b179de265ee7e8", "sections": [6, 8, 10]}
    if (proof.functions != (leaf,) or record["proof_id"] != "equal" or
            record["expected_statement"] != f"tests/runner/lean/Expected{proof.stem}Standard.lean" or
            record["image"] != f"lean/Models/{proof.stem}Image.lean" or
            record["reference"] != reference or scope["reference"]["commit"] != reference["ethlib_commit"] or
            record["architecture_standard"] != standard or scope["standard"]["commit"] != standard["commit"] or
            record["callees"] != ["crypto_" + name for name in dict.fromkeys(calls.split())] or
            not record["runtime_binding"].strip() or set(record["targets"]) != set(proof.claims)):
        raise ValueError(f"{proof.name} differs from the reviewed scope")
    for target, claim in proof.claims.items():
        isa = next(arch for arch in ISAS if arch in target)
        code, stack = {"arm64": ("ARM", 4032), "x86_64": ("X86", 3856), "riscv64": ("RISCV", 4064)}[isa]
        expected = {
            "abi": claim["profile"], "entries": [leaf], "theorems": claim["theorems"],
            "statement_modules": {leaf: f"lean/Proofs/{proof.stem}/{code}Equal.lean"},
            "stack_bytes": stack,
            "step_bound": f"Crypto.{proof.namespace}.{isa.upper()}.Journey.limit scope context "
                          "(layout.buffers arg) arg.blobs.size",
        }
        if isa == "riscv64":
            expected["compressed_return_fetch_suffix_hex"] = "0000"
        if record["targets"][target] != expected:
            raise ValueError(f"{proof.name} differs from the reviewed {target} claim")


def check_logs(output, proof, audit):
    def exact(suffix, lines):
        if (output / f"{proof.name}-{suffix}.log").read_bytes() != b"".join(
                (line + "\n").encode() for line in lines):
            raise ValueError(f"{proof.name} incomplete or unexpected {suffix} evidence")

    rv, = (name for name in proof.theorems if ".RISCV64." in name)
    expected = {f"AXIOMS PASS {name}" for name in proof.theorems}
    expected.update(f"FPCR FRAME PASS Crypto.{proof.namespace}.ARM64.Native.{name}"
                    for name in ("Call.realize", "Scheduled.preservesFPCR"))
    expected.update(f"ENTRY PASS Crypto.{proof.namespace}.{isa}.Native.Prefix.call"
                    for isa in ("ARM64", "X86_64", "RISCV64"))
    expected.update(f"ENTRY PASS Crypto.{proof.namespace}.Examples.{name}"
                    for name in ("witnesses", "grants"))
    sail = f"SAIL CLAIM PASS {rv}"
    if audit.count(sail) != 1:
        raise ValueError(f"{proof.name} requires the scheduled Sail claim audit")
    for line in audit:
        if line == sail:
            continue
        match = re.fullmatch(r"([^:]+): \[([^]]+)\]", line)
        if (not match or match[1] not in expected or
                sorted(match[2].split(", ")) != ["Classical.choice", "Quot.sound", "propext"]):
            raise ValueError(f"{proof.name} unexpected declaration or axiom set")
        expected.remove(match[1])
    if expected:
        raise ValueError(f"{proof.name} missing theorem audits {sorted(expected)}")
    exact("statement", [])
    exact("decode", [])
    exact("oracle", ["blob 14 EthLib vectors"])
    profiles = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
    exact("direct", [f"{target}: 56 {proof.functions[0]} ABI vectors passed" for target in profiles])
    exact("mutations", [f"linux-{isa} rejected 4 altered KZG bindings" for isa in ISAS])
    for isa in ("ARM", "X86", "RISCV"):
        exact(f"{isa}-kernel", [f"leanchecker --fresh Proofs.{proof.stem}.{isa}Equal passed"])

"""Check the reviewed KZG wrapper claims against the scope and evidence."""

import json
import re

from check_kzg_batch_linked_images import ENTRIES, ISAS


FAMILIES = {
    "KzgVerifyBlobKzgProofBatch": ("verifyBlobKzgProofBatch", "Core", "blob", 14, (4032, 3856, 4064)),
    "KzgVerifyCellKzgProofBatch": ("verifyCellKzgProofBatch", "Cells", "cell", 17, (4096, 3952, 4064)),
    "KzgRecoverCellsAndKzgProofs": ("recoverCellsAndKzgProofs", "Recovery", "recover", 13, (2560, 2456, 2720)),
}


def step_bound(op, isa):
    if op == "recover":
        return "Entrance.Success.total arg"
    if op == "cell":
        args = {"arm64": "image program.place layout arg cpu", "x86_64": "image program.place arg",
                "riscv64": "program.place arg"}
        return "Validation.limit " + args[isa]
    return "Journey.limit scope context (layout.buffers arg) arg.blobs.size"


def check_scope(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())
    record = scope[proof.name.replace("-", "_") + "_equal"]
    leaf, _, calls = ENTRIES[proof.stem]
    entry, source, op, _, stacks = FAMILIES[proof.stem]
    reference = {
        "adapter": f"lean/Reference/{proof.stem}.lean",
        "upstream_entry": f"EthLib.Cryptography.Kzg.{entry}",
        "upstream_file": f"EthLib/Cryptography/Kzg/{source}.lean",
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
        code = {"arm64": "ARM", "x86_64": "X86", "riscv64": "RISCV"}[isa]
        expected = {
            "abi": claim["profile"], "entries": [leaf], "theorems": claim["theorems"],
            "statement_modules": {leaf: f"lean/Proofs/{proof.stem}/{code}Equal.lean"},
            "stack_bytes": stacks[ISAS.index(isa)],
            "step_bound": f"Crypto.{proof.namespace}.{isa.upper()}.{step_bound(op, isa)}",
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
    _, _, op, count, _ = FAMILIES[proof.stem]
    admission = "Prefix.call" if op == "blob" else "Call.code"
    examples = {"blob": ("witnesses", "grants"), "cell": ("grants", "witnesses", "valid", "frames", "parsed", "success"),
                "recover": ("grants", "witnesses", "valid", "frames", "zero_parsed", "success")}
    expected.update(f"ENTRY PASS Crypto.{proof.namespace}.{isa}.Native.{admission}"
                    for isa in ("ARM64", "X86_64", "RISCV64"))
    expected.update(f"ENTRY PASS Crypto.{proof.namespace}.Examples.{name}"
                    for name in examples[op])
    if op != "blob":
        segment = "hashSegment" if op == "cell" else "executionSegments"
        expected.add(f"ENTRY PASS Crypto.{proof.namespace}.RISCV64.Native.{segment}")
    sail = f"SAIL CLAIM PASS {rv}"
    if audit.count(sail) != 1:
        raise ValueError(f"{proof.name} requires the scheduled Sail claim audit")
    for line in audit:
        if line == sail:
            continue
        match = re.fullmatch(r"([^:]+): \[([^]]+)\]", line)
        if not match or match[1] not in expected:
            raise ValueError(f"{proof.name} unexpected declaration or axiom set")
        axioms = match[2].split(", ")
        required = ["Classical.choice", "Quot.sound", "propext"]
        if op == "recover" and match[1] == f"FPCR FRAME PASS Crypto.{proof.namespace}.ARM64.Native.Scheduled.preservesFPCR":
            required = ["Quot.sound", "propext"]
        if sorted(axioms) != required:
            raise ValueError(f"{proof.name} unexpected declaration or axiom set")
        expected.remove(match[1])
    if expected:
        raise ValueError(f"{proof.name} missing theorem audits {sorted(expected)}")
    exact("statement", [])
    exact("decode", [])
    exact("oracle", [f"{op} {count} EthLib vectors"])
    profiles = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
    exact("direct", [f"{target}: {count*4} {proof.functions[0]} ABI vectors passed" for target in profiles])
    exact("mutations", [f"linux-{isa} rejected 4 altered KZG bindings" for isa in ISAS])
    if op == "blob":
        for isa in ("ARM", "X86", "RISCV"):
            exact(f"{isa}-kernel", [f"leanchecker --fresh Proofs.{proof.stem}.{isa}Equal passed"])
    else:
        exact("kernel", ["leanchecker --fresh Proofs.KzgCellBatchAll passed"])

"""Validate linked P-256 projective tests and replay the reference bridge."""
from hashlib import sha256
import re
import subprocess
import sys


RECORDS = {
    "mul": ("987d41377154380da09c885974bc3fe09b2b1d23b65048333edcee49463afc27",
            (3378849, 2631578, 4314812), "EthLibBridge",
            ("reference_eq_ethlib_mulBits", "reference_eq_ethlib_mul")),
    "affine": ("2c8383c495a5d2269c91032c6797679a74d247721c3670bc2100c513cf685ddb",
               (146477, 114247, 180964), "Reference.P256PointAffineEthLib",
               ("reference_eq_ethlibPair", "ethlibPoint_infinity", "reference_infinity", "ethlibPoint_affine")),
    "add": ("d8abf867664423db227fd40a76d3c4bb97ef021c041a40396da8fc2c94392853",
            (6960, 5399, 8919), "EthLibComplete",
            ("reference_eq_ethlib_add", "zero_tuple_add_finite_counterexample")),
    "double": ("655ff62f792e9eccf68ffb5c2beadb847caa5c53cd5a3d8da584a513056af4ab",
               (6074, 4719, 7761), "EthLibBridge",
               ("reference_eq_ethlib_double", "infinity_double", "zero_y_double")),
}


def validate(output, proof):
    op = proof.name.rsplit("-", 1)[1]
    digest, counts, _, names = RECORDS[op]
    stem = proof.name

    def log(kind):
        return (output / f"{stem}-{kind}.log").read_text().splitlines()

    if sha256((output / f"{stem}-inputs.txt").read_bytes()).hexdigest() != digest:
        raise ValueError(f"{stem} reference records differ")
    expected = {f"Crypto.{proof.namespace}.{name}" for name in names}
    audited = []
    for line in log("ethlib-axioms"):
        parsed = re.fullmatch(r"AXIOMS PASS ([\w.]+): \[(.*)\]", line)
        if not parsed or set(parsed[2].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError(f"{stem} invalid EthLib audit")
        audited.append(parsed[1])
    replayed = [line[12:] for line in log("ethlib-kernel") if line.startswith("KERNEL PASS ")]
    for checked in (audited, replayed):
        if len(checked) != len(expected) or set(checked) != expected:
            raise ValueError(f"{stem} incomplete EthLib replay")
    callers = " in both callers" if op == "add" else ""
    expected_mutations = [f"{isa}: rejected setup and target mutations{callers}"
                          for isa in ("arm64", "riscv64", "x86_64")]
    if op in ("affine", "mul"):
        count = 5 if op == "mul" else 4
        expected_mutations = [f"{isa}: rejected {count} setup and {count} target mutations"
                              for isa in ("arm64", "x86_64", "riscv64")]
    if log("mutations") != expected_mutations:
        raise ValueError(f"{stem} caller mutation checks differ")
    records = 32 if op == "mul" else 260
    pairs = ("0/15", "20/29") if op == "mul" else ("0/2", "23/259")
    profiles, direct, paired = {}, [], []
    for isa, count in zip(("x86_64", "arm64", "riscv64"), counts):
        for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
            for suffix in (("",) if isa == "riscv64" else ("", "-sha")):
                profile = f"{system}-{isa}{suffix}"
                if system == "linux":
                    direct.append(f"{profile}: {records} direct ABI vectors passed")
                paired.extend(f"{profile} pair {pair}: {count} matching events" for pair in pairs)
                profiles[profile] = count
    if log("direct") != direct or log("trace") != paired or profiles.keys() != proof.claims.keys():
        raise ValueError(f"{stem} incomplete ABI or paired trace evidence")
    return {"reference_records": records, "reference_sha256": digest, "paired_event_counts": profiles,
            "ethlib_replayed": sorted(expected)}


def fresh(root, suite, build, output, proof, lean):
    stem = proof.name
    op = stem.rsplit("-", 1)[1]
    _, _, bridge, names = RECORDS[op]
    leaf = proof.module.removesuffix("Equal")
    module = bridge if bridge.startswith("Reference.") else f"Proofs.{leaf}.{bridge}"
    subprocess.run(["lake", "build", f"+{module}:olean"], cwd=root, check=True)
    subprocess.run([*lean, "--trust=0", suite / f"lean/{leaf}Vectors.lean"], cwd=root, check=True)
    subprocess.run(["lake", "env", "leanchecker", "--fresh", f"Proofs.{proof.module}"], cwd=root, check=True)
    jobs = {
        "inputs.txt": [*lean, "--run", suite / f"lean/Generate{leaf}.lean"],
        "ethlib-axioms.log": [*lean, "--trust=0", suite / f"lean/Check{leaf}EthLib.lean"],
        "ethlib-kernel.log": [*lean, "--run", suite / "lean/ReplayEqual.lean", module,
                              *(f"Crypto.{proof.namespace}.{name}" for name in names)],
        "mutations.log": [sys.executable, "-I", suite / "test_p256_projective_callers.py",
                          "--build", build.resolve(), "--operation", op],
        "trace.log": [sys.executable, "-I", suite / "check_p256_projective_trace.py",
                      "--build", build.resolve(), "--operation", op],
        "direct.log": [sys.executable, "-I", suite / f"check_p256_point_{op}_vectors.py", "--build", build.resolve()],
    }
    if op in ("affine", "mul"):
        jobs["mutations.log"] = [sys.executable, "-I", suite / f"test_p256_point_{op}_callers.py",
                                 build.resolve()]
    for kind, command in jobs.items():
        if subprocess.check_output(command, cwd=root) != (output / f"{stem}-{kind}").read_bytes():
            raise ValueError(f"{stem} fresh {kind} differs")

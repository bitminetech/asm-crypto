"""Check the paired traces and reference records for the P-256 key routines."""
from hashlib import sha256
import subprocess
import sys


def validate(output, proof):
    public = proof.name == "p256-public-key"
    pairs = ("0/1", "2/3") if public else ("369/375", "4/374")
    counts = ((65, 3525509), (69, 2745992), (207, 4496262)) if public else (
        (2257, 3527625), (1803, 2747660), (3207, 4499103))
    profiles, traces, direct = {}, [], []
    for arch, events in zip(("x86_64", "arm64", "riscv64"), counts):
        for os in (("linux",) if arch == "riscv64" else ("linux", "windows", "macos")):
            for suffix in (("",) if arch == "riscv64" else ("", "-sha")):
                target = f"{os}-{arch}{suffix}"
                profiles[target] = list(events)
                traces.extend(f"{target} pair {pair}: {n} matching events" for pair, n in zip(pairs, events))
                if os == "linux":
                    direct.append(f"{target}: 32 direct ABI vectors passed")
    if profiles.keys() != proof.claims.keys() or (
            output / f"{proof.name}-trace.log").read_text().splitlines() != traces:
        raise ValueError(f"{proof.name} paired executions differ")
    if public:
        digest = sha256((output / "p256-public-key-inputs.txt").read_bytes()).hexdigest()
        if digest != "4a393ce18bd06f153428dc2b0113cccc2b84e3940fc3cff1d608cc0f78ff5253":
            raise ValueError("P-256 public key records differ")
        if (output / "p256-public-key-direct.log").read_text().splitlines() != direct:
            raise ValueError("P-256 public key ABI check differs")
        return {"reference_records": 32, "reference_sha256": digest, "paired_event_counts": profiles}
    return {"paired_event_counts": profiles}


def fresh(root, suite, build, output, proof, lean):
    subprocess.run(["lake", "env", "leanchecker", "--fresh", f"Proofs.{proof.module}"],
                   cwd=root, check=True)
    jobs = {"trace.log": [sys.executable, "-I", suite / "check_p256_key_trace.py",
                          "--operation", proof.name.removeprefix("p256-"), "--build", build.resolve()]}
    if proof.name == "p256-public-key":
        jobs.update({
            "inputs.txt": [*lean, "--run", suite / "lean/GenerateP256PublicKey.lean"],
            "bridge-axioms.log": [*lean, "--trust=0", suite / "lean/CheckP256PublicKeyBridge.lean"],
            "bridge-kernel.log": [*lean, "--run", suite / "lean/ReplayEqual.lean",
                                  "Proofs.P256PublicKey.GeneratorBridge", "Crypto.P256.PublicKey.derive_eq_ethlib"],
            "direct.log": [sys.executable, "-I", suite / "check_p256_public_key_vectors.py",
                           "--build", build.resolve()],
        })
    for kind, cmd in jobs.items():
        if subprocess.check_output(cmd, cwd=root) != (output / f"{proof.name}-{kind}").read_bytes():
            raise ValueError(f"{proof.name} regenerated {kind} differs")

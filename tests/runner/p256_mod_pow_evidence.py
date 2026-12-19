"""Check P-256 caller, ABI, reference and two-run evidence."""
from hashlib import sha256


def validate(output, proof):
    def lines(kind):
        return (output / f"{proof.name}-{kind}.log").read_text().splitlines()

    digest = sha256((output / f"{proof.name}.bin").read_bytes()).hexdigest()
    op = proof.name.rsplit("-", 1)[1]
    hashes = {
        "add": "57e3aab7968ea7adc07d5116c33c937141257e316871a10a431443b9dec5977b",
        "sub": "223ba8b44fda12c06d07c24f344585a2dbf74c194c69c6c6cbf5fd3dcf1418ce",
        "mul": "be00006e311a8df87df143eb4b0da18c756e8d7cd393eeffa4b2981959f1c5d4",
        "pow": "acf073585dacfc1dd4007e8a4c5816ce5e078abea608c4953db347ec15d312d6",
    }
    if digest != hashes[op]:
        raise ValueError("P-256 reference inputs differ")
    if lines("reference") != [f"200 P-256 modular {op} records passed"]:
        raise ValueError("P-256 reference results differ")
    if op == "pow" and lines("mutations") != [
            f"{isa}: rejected 3 setup and 3 target mutations" for isa in ("arm64", "riscv64", "x86_64")]:
        raise ValueError("P-256 exponentiation caller mutation coverage differs")
    events = {
        "pow": {"x86_64": (191569, 160162), "arm64": (149335, 124888), "riscv64": (237164, 198014)},
        "add": {"x86_64": (54, 54), "arm64": (40, 40), "riscv64": (82, 82)},
        "sub": {"x86_64": (53, 53), "arm64": (39, 39), "riscv64": (70, 70)},
        "mul": {"x86_64": (355, 355), "arm64": (276, 276), "riscv64": (445, 445)},
    }[op]
    profiles = {}
    direct, paired = [], []
    for isa, counts in events.items():
        for system in (("linux",) if isa == "riscv64" else ("linux", "windows", "macos")):
            for suffix in (("",) if isa == "riscv64" else ("", "-sha")):
                profile = f"{system}-{isa}{suffix}"
                if system == "linux":
                    direct.append(f"{profile}: 200 direct ABI vectors passed")
                for i, count in zip((9, 108), counts):
                    paired.append(f"{profile} case {i}: {count} matching events")
                profiles[profile] = list(counts)
    if lines("direct") != direct:
        raise ValueError("P-256 modular arithmetic direct ABI records differ")
    if lines("trace") != paired or profiles.keys() != proof.claims.keys():
        raise ValueError("P-256 modular arithmetic two-run traces differ")
    return {"paired_event_counts": profiles, "reference_records": 200, "reference_sha256": digest}

"""Validate the direct ABI, retry, pinned reference and paired execution logs."""
from hashlib import sha256
import json
from pathlib import Path


SIGN_HASH = "ff22a2315a00f9e056792e027c2d729e7285f1b6e3ed18090f0c0825deb3f1f5"
VERIFY_HASH = "44ce97d9a13f9a4472114800d209d5a5689c98b5631829ead208abbd5166cc2b"
COUNTS = {
    # Rejected keys, then full signing and verification paths.
    "x86_64": (63, 102, 49577937, 5906716),
    "x86_64-sha": (63, 102, 48698431, 5906716),
    "arm64": (71, 120, 38807165, 4621716),
    "arm64-sha": (71, 120, 38096665, 4621716),
    "riscv64": (208, 273, 62710344, 7476628),
}


def registration(root, claims):
    scope = json.loads((root / "lean/verification-scope.json").read_text())
    entry = scope["secp256k1_sign_equal"]
    leaf = "crypto_secp256k1_sign"
    if (entry["proof_id"] != "equal" or len(claims) != 13 or entry["targets"].keys() != claims.keys()
            or entry["expected_statement"] != "tests/runner/lean/ExpectedSecp256k1Sign.lean"
            or entry["artifact_check"] != "tests/runner/check_secp256k1_sign_linked_images.py"
            or entry["image"] != "lean/Models/Secp256k1SignImage.lean"):
        raise ValueError("secp256k1 signing scope or artifact binding differs")
    for name, row in entry["targets"].items():
        profile = row["abi"] + (" accelerated" if name.endswith("-sha") else "")
        if (row["entries"] != [leaf] or row["statement_modules"] != {leaf: "lean/Proofs/Secp256k1Sign.lean"}
                or claims[name] != {"profile": profile, "theorems": row["theorems"]}):
            raise ValueError(f"wrong signing theorem, module or ABI for {name}")
    ref = entry["reference"]
    required = {"lean/Reference/Secp256k1Sign.lean",
                "lean/Imports/ethlib/EthLib/Cryptography/Secp256k1/Sign.lean",
                "lean/Imports/ethlib/EthLib/Cryptography/Rfc6979.lean",
                "lean/Imports/ethlib/EthLib/Cryptography/Hash/Hmac.lean",
                "lean/Imports/ethlib/EthLib/Cryptography/Hash/Sha256.lean"}
    if (ref["entry"] != "Crypto.Secp256k1.Sign.reference" or not required.issubset(ref["modules"])
            or ref["commit"] != scope["reference"]["commit"]
            or ref["commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8"
            or not all((root / path).is_file() for path in ref["modules"])):
        raise ValueError("secp256k1 signing reference or EthLib pin differs")


def validate(output, proof):
    def lines(kind):
        return (output / f"{proof.name}-{kind}.log").read_text().splitlines()

    for name, expected in (("sign", SIGN_HASH), ("verify", VERIFY_HASH)):
        data = (output / "secp256k1" / f"{name}.bin").read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"secp256k1 {name} reference inputs differ")
    if lines("reference") != ["161 EthLib secp256k1 signing vectors passed"]:
        raise ValueError("secp256k1 signing reference output differs")
    if lines("mutations") != [f"{isa}: rejected {count} setup and {count} target mutations"
                              for isa, count in (("arm64", 16), ("riscv64", 14), ("x86_64", 16))]:
        raise ValueError("secp256k1 signing call mutation coverage differs")
    header = ["161 sign records", "897 verify records"]
    native = header.copy()
    paired = header.copy()
    profiles = {}
    for isa in ("x86_64", "arm64", "riscv64"):
        systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
        variants = (isa,) if isa == "riscv64" else (isa, isa + "-sha")
        native.append("16 selection positions and two exhaustion cases passed")
        for variant in variants:
            native.extend((f"linux-{variant}", "sign.bin passed 161 records", "verify.bin passed 897 records"))
        for system in systems:
            for variant in variants:
                profile = f"{system}-{variant}"
                bad_key, bad_peer, sign, verify = COUNTS[variant]
                paired.extend((profile, f"sign rejected keys: {bad_key} matching events",
                               f"verify rejected keys: {bad_peer} matching events",
                               f"sign: {sign} matching events, 161 records passed plus injected status 23",
                               f"verify: {verify} matching events, 897 records passed"))
                profiles[profile] = {"valid_key": sign, "invalid_key": bad_key}
    if [Path(line).name for line in lines("native")] != native:
        raise ValueError("secp256k1 packed ABI or retry coverage differs")
    if lines("trace") != paired or profiles.keys() != proof.claims.keys():
        raise ValueError("secp256k1 signing paired traces or profiles differ")
    return {"paired_instruction_counts": profiles, "ethlib_signatures": 161, "sign_input_sha256": SIGN_HASH}

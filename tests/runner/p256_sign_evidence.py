"""Validate the direct ABI, retry, pinned reference and paired execution logs."""
from hashlib import sha256
import json


SIGN_HASH = "df0400ca4146f699197514c00f184007f28fb112ed5fb1b5488cbddc4ca6f0ac"
VERIFY_HASH = "60d97ab4a7a3f543301753de573e0987d9c7e9bfd25c75b55b946cf8fadd09e5"
COUNTS = {
    # Rejected keys, then full signing and verification paths.
    "x86_64": (63, 74, 60007548, 7076299),
    "x86_64-sha": (63, 74, 59128042, 7076299),
    "arm64": (71, 97, 46763821, 5511659),
    "arm64-sha": (71, 97, 46053321, 5511659),
    "riscv64": (208, 129, 76414825, 9024369),
}


def registration(root, proof):
    claims = proof.claims
    op = {"p256-sign": "sign", "p256-verify": "verify"}[proof.name]
    module = f"P256{op.title()}"
    scope = json.loads((root / "lean/verification-scope.json").read_text())
    entry = scope[f"p256_{op}_equal"]
    leaf = f"crypto_p256_{op}"
    if (entry["proof_id"] != "equal" or len(claims) != 13 or entry["targets"].keys() != claims.keys()
            or entry["expected_statement"] != f"tests/runner/lean/Expected{module}.lean"
            or entry["artifact_check"] != "tests/runner/check_p256_sign_linked_images.py"
            or entry["image"] != f"lean/Models/{module}Image.lean"):
        raise ValueError("p256 ECDSA scope or artifact binding differs")
    for name, row in entry["targets"].items():
        profile = row["abi"] + (" accelerated" if name.endswith("-sha") else "")
        if (row["entries"] != [leaf] or row["statement_modules"] != {leaf: f"lean/Proofs/{module}.lean"}
                or claims[name] != {"profile": profile, "theorems": row["theorems"]}):
            raise ValueError(f"wrong ECDSA theorem, module or ABI for {name}")
    ref = entry["reference"]
    upstream = "lean/Imports/ethlib/EthLib/Cryptography/"
    required = {f"lean/Reference/{module}.lean"}
    if op == "sign":
        required.update(upstream + path for path in
                        ("Secp256r1/Curve.lean", "Rfc6979.lean", "Hash/Hmac.lean", "Hash/Sha256.lean"))
    else:
        required.update(upstream + path for path in
                        ("Secp256r1/Curve.lean", "Secp256r1/Encoding.lean", "Ecdsa/Curve.lean"))
    if (ref["entry"] != f"Crypto.P256.{op.title()}.reference" or not required.issubset(ref["modules"])
            or ref["commit"] != scope["reference"]["commit"]
            or ref["commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8"
            or not all((root / path).is_file() for path in ref["modules"])):
        raise ValueError("p256 ECDSA reference or EthLib pin differs")


def validate(output, proof):
    def lines(kind):
        return (output / f"{proof.name}-{kind}.log").read_text().splitlines()

    for name, expected in (("sign", SIGN_HASH), ("verify", VERIFY_HASH)):
        data = (output / "p256" / f"{name}.bin").read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"p256 {name} reference inputs differ")
    signing = proof.name == "p256-sign"
    records = "161 EthLib P-256 signing" if signing else "1061 EthLib P-256 verification"
    if lines("reference") != [f"{records} vectors passed"]:
        raise ValueError("p256 ECDSA reference output differs")
    sites = (("arm64", 16), ("riscv64", 14), ("x86_64", 16)) if signing else (
        ("arm64", 13), ("riscv64", 13), ("x86_64", 13))
    if lines("mutations") != [f"{isa}: rejected {count} setup and {count} target mutations"
                              for isa, count in sites]:
        raise ValueError("p256 ECDSA call mutation coverage differs")
    header = ["161 sign records", "1061 verify records"]
    paired = header.copy()
    profiles = {}
    for isa in ("x86_64", "arm64", "riscv64"):
        systems = ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")
        variants = (isa,) if isa == "riscv64" else (isa, isa + "-sha")
        for system in systems:
            for variant in variants:
                profile = f"{system}-{variant}"
                bad_key, bad_peer, sign, verify = COUNTS[variant]
                paired.extend((profile, f"sign rejected keys: {bad_key} matching events",
                               f"verify rejected keys: {bad_peer} matching events",
                               f"sign: {sign} matching events, 161 records passed plus injected status 22",
                               f"verify: {verify} matching events, 1061 records passed"))
                profiles[profile] = {"valid_key": sign if signing else verify,
                                     "invalid_key": bad_key if signing else bad_peer}
    if lines("trace") != paired or profiles.keys() != proof.claims.keys():
        raise ValueError("p256 ECDSA paired traces or profiles differ")
    if not signing:
        return {"paired_instruction_counts": profiles, "ethlib_verifications": 1061, "verify_input_sha256": VERIFY_HASH}
    return {"paired_instruction_counts": profiles, "ethlib_signatures": 161, "sign_input_sha256": SIGN_HASH}

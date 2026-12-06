"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR [ARM64_EQUAL_RECEIPT]
       [--x86-equal-receipt PATH] [--riscv64-equal-receipt PATH] [--hmac-equal-receipt PATH] [--hkdf-equal-receipt PATH]
       [--keccak-equal-receipt PATH] [--chacha-equal-receipt PATH] [--poly1305-equal-receipt PATH]
       [--aead-equal-receipt PATH] [--ctr-equal-receipt PATH] [--aes-core-equal-receipt PATH] [--sha512-init-equal-receipt PATH] [--x25519-cswap-equal-receipt PATH]
       [--kzg-cell-indices-equal-receipt PATH] [--x25519-add-equal-receipt PATH] [--ed25519-fe-add-equal-receipt PATH] [--ed25519-fe-freeze-equal-receipt PATH] [--x25519-sub-equal-receipt PATH] [--ed25519-fe-sub-equal-receipt PATH] [--x25519-mul-a24-equal-receipt PATH] [--x25519-mul-equal-receipt PATH] [--x25519-invert-equal-receipt PATH] [--ed25519-fe-mul-equal-receipt PATH] [--bls-fp-neg-equal-receipt PATH] [--bls-g1-neg-equal-receipt PATH] [--bls-g2-neg-equal-receipt PATH] [--bls-fp-sub-equal-receipt PATH] [--bls-fp-add-equal-receipt PATH] [--bls-fp2-add-equal-receipt PATH] [--bls-fp2-sub-equal-receipt PATH] [--bls-fp2-neg-equal-receipt PATH] [--bls-fp6-add-equal-receipt PATH] [--bls-fp6-sub-equal-receipt PATH] [--bls-fp6-neg-equal-receipt PATH] [--bls-fp12-conjugate-equal-receipt PATH] [--bls-fp2-mul-nr-equal-receipt PATH] [--p256-mod-mul-equal-receipt PATH] [--secp256k1-mod-mul-equal-receipt PATH] [--bls-fp-mul-equal-receipt PATH] [--bls-fp6-mul-v-equal-receipt PATH] [--kzg-fr-canonical-equal-receipt PATH] [--kzg-fr-sub-equal-receipt PATH] [--kzg-fr-add-equal-receipt PATH] [--kzg-fr-mul-equal-receipt PATH] [--kzg-fr-from-digest-equal-receipt PATH] [--kzg-fr-inverse-equal-receipt PATH] [--kzg-domain-equal-receipt PATH] [--kzg-shift-vals-equal-receipt PATH] [--kzg-roots-of-unity-equal-receipt PATH] [--kzg-fr-pow-equal-receipt PATH] [--kzg-fr-to-bytes-equal-receipt PATH] [--kzg-fr-from-bytes-equal-receipt PATH] [--bls-secret-key-equal-receipt PATH] [--kzg-blob-to-poly-equal-receipt PATH] [--kzg-challenge-equal-receipt PATH] [--kzg-fr-from-u64-equal-receipt PATH] [--kzg-fr-neg-equal-receipt PATH] [--kzg-bit-reversal-equal-receipt PATH]
       [--modular-equal-receipt FAMILY PATH] ...
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>.txt: the runner output of each target.
  Its "FUNCTION <name> PASS" lines give the functions whose vectors all passed.
- BUILD_DIR holds linux-<isa>/calls.txt from platform/check.py: the calls
  each function makes.

An OS cell gets a tick when that target's runner printed PASS for the
function. A function with no vectors of its own (an L0 helper) is tested
through the functions that call it: it gets a tick when every L2 or L3
function that reaches it passed on that target. A missing results file leaves the
cells of its target empty. Each crypto_sha256 proof cell requires a current
checked receipt and passing vectors on every supported target for that ISA.
Each HMAC proof cell requires its checked claim and a Linux vector pass for
that ISA.
"""

import argparse
import glob
import hashlib
import json
import os
import re
import sys
import subprocess
from functools import partial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_arm64_artifacts import TARGETS as ARM64_TARGETS, verify_evidence
from prepare_arm64_equal_review import EXPECTED, source_digest

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


def validate_equal_receipt(receipt_path, build_dir, root):
    """Bind the CI proof job's technical receipt to current sources/builds.

    Receipt authenticity comes from the successful proof job and its artifact;
    this consumer does not authenticate an arbitrary user-supplied JSON file.
    """
    from legacy_sha256_replay import replay_fields

    root, build_dir = Path(root).resolve(), Path(build_dir).resolve()
    receipt = json.loads(Path(receipt_path).read_text())
    required = {"function": "crypto_sha256", "proof_id": "equal", "isa": "arm64",
                "theorem": "Crypto.ARM64.sha256.equal", "targets": ARM64_TARGETS,
                "supporting_checks": "passed",
                "statement_comparison": "passed"}
    if not isinstance(receipt, dict) or any(receipt.get(k) != v for k, v in required.items()):
        raise ValueError("receipt does not identify the complete checked ARM64 SHA-256 claim")
    replay_fields(root, receipt, build_dir)
    if type(receipt.get("schema")) is not int or receipt["schema"] != 1 or receipt.get("checked") is not True:
        raise ValueError("receipt is not checked schema 1")
    for key in ("expected_manifest_sha256", "expected_statement_sha256"):
        if not isinstance(receipt.get(key), str) or not re.fullmatch(r"[0-9a-f]{64}", receipt[key]):
            raise ValueError("receipt lacks a selected statement pin")
    if receipt["expected_statement_sha256"] != hashlib.sha256(EXPECTED.encode()).hexdigest():
        raise ValueError("receipt expected statement differs from the registered baseline")
    commit = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if receipt.get("git_commit") != commit:
        raise ValueError("receipt belongs to a different source commit")
    sources = receipt.get("source_sha256")
    if not isinstance(sources, dict) or "lean/Proofs/ARM64/NativeEqual.lean" not in sources:
        raise ValueError("receipt lacks the semantic source closure")
    for relative, digest in sources.items():
        if not isinstance(relative, str) or not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError("invalid semantic source digest")
        path = (root / relative).resolve()
        if not path.is_relative_to(root) or source_digest(root, path) != digest:
            raise ValueError("receipt semantic dependency differs: " + relative)
    verify_evidence(root, build_dir, receipt.get("artifacts"))
    return True


def checked_equal(receipt_path, build_dir, root):
    if receipt_path is None:
        return False
    try:
        return validate_equal_receipt(receipt_path, build_dir, root)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        print("ARM64 equal receipt ignored: " + str(error), file=sys.stderr)
        return False


def checked_x86_equal(receipt_path, build_dir, root):
    if receipt_path is None:
        return False
    try:
        from legacy_sha256_replay import replay_fields
        from check_x86_64_equal_pin import EXPECTED as expected, TARGETS, THEOREM, check_artifacts, source_paths
        root = Path(root).resolve()
        receipt = json.loads(Path(receipt_path).read_text())
        fields = {"schema": 1, "function": "crypto_sha256", "proof_id": "equal", "isa": "x86_64",
                  "theorem": THEOREM, "targets": TARGETS, "supporting_checks": "passed",
                  "statement_comparison": "passed"}
        if (not isinstance(receipt, dict) or any(receipt.get(k) != v for k, v in fields.items()) or
                type(receipt.get("schema")) is not int or receipt.get("checked") is not True):
            raise ValueError("receipt does not identify the complete checked x86-64 SHA-256 proof")
        replay_fields(root, receipt, Path(build_dir).resolve())
        if (not re.fullmatch("[0-9a-f]{64}", receipt.get("expected_manifest_sha256", "")) or
                receipt.get("expected_statement_sha256") != hashlib.sha256(expected.encode()).hexdigest()):
            raise ValueError("receipt lacks its selected x86-64 statement pin")
        commit = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
        if receipt.get("git_commit") != commit:
            raise ValueError("receipt belongs to a different source commit")
        sources = {str(path.relative_to(root)): source_digest(root, path) for path in source_paths(root)}
        if receipt.get("source_sha256") != sources:
            raise ValueError("receipt x86-64 semantic closure differs")
        if receipt.get("artifacts") != check_artifacts(Path(build_dir), root):
            raise ValueError("receipt x86-64 artifact identities differ")
        return True
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        print("x86-64 equal receipt ignored: " + str(error), file=sys.stderr)
        return False


def checked_riscv64_equal(receipt_path, build_dir, root):
    if receipt_path is None:
        return False
    try:
        from check_riscv64_equal_pin import validate_receipt
        receipt = json.loads(Path(receipt_path).read_text())
        return validate_receipt(Path(root).resolve(), Path(build_dir).resolve(), receipt)
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        print("RV64 equal receipt ignored: " + str(error), file=sys.stderr)
        return False


def documented():
    """[(path, [(function, role)])] in document order."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8", errors="replace") as f:
        text = f.read()
    # The file holds the output of the runner of each archive: a FAIL of either clears the tick.
    good = {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", text, re.M)}
    return good - {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) FAIL\s*$", text, re.M)}


def callers(build_dir, isa):
    """{callee: {callers}} from calls.txt."""
    graph = {}
    path = os.path.join(build_dir, f"linux-{isa}", "calls.txt")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                caller, callee = line.split()
                graph.setdefault(callee, set()).add(caller)
    return graph


def reaching_l2(function, graph, roles):
    """The L2 and L3 functions that call function, directly or through others."""
    seen, todo, found = set(), [function], set()
    while todo:
        for caller in graph.get(todo.pop(), ()):
            if caller in seen:
                continue
            seen.add(caller)
            if roles.get(caller) in ("L2", "L3"):
                found.add(caller)
            todo.append(caller)
    return found


def tick(function, role, os_name, isa, results_dir, graph, roles):
    if (os_name, isa) not in SUPPORTED:
        return False
    ok = passed(results_dir, os_name, isa)
    if function in ok:
        return True
    if role in ("L2", "L3"):
        return False
    tested_by = reaching_l2(function, graph, roles)
    return bool(tested_by) and tested_by <= ok


def checked_hmac_equal(receipt_path, build_dir, root, *, sources=None, hkdf=False, keccak=False, chacha=False, poly1305=False, aead=False, ctr=False, aes_core=False,
                       sha512_init=False, x25519_cswap=False,
                       kzg_cell_indices=False, x25519_add=False, ed25519_fe_add=False, ed25519_fe_freeze=False, x25519_sub=False, ed25519_fe_sub=False, x25519_mul_a24=False, x25519_mul=False, ed25519_fe_mul=False, bls_fp_neg=False, bls_g1_neg=False, bls_g1_double=False, bls_g1_add=False, bls_g1_add_select=False, bls_g1_add_affine=False, bls_g2_double=False, bls_fp_sqrt=False, bls_g2_neg=False, bls_fp_sub=False, kzg_fr_sub=False, kzg_fr_add=False, kzg_fr_mul=False, kzg_fr_from_digest=False, kzg_fr_inverse=False, kzg_domain=False, kzg_shift_vals=False, kzg_roots_of_unity=False, kzg_fr_pow=False, kzg_fr_to_bytes=False, kzg_fr_from_bytes=False, bls_secret_key=False, kzg_blob_to_poly=False, kzg_challenge=False, kzg_fr_from_u64=False, kzg_fr_neg=False, kzg_bit_reversal=False, aes_ghash=False, aes_gcm_ae=False, aes_gcm_ad=False, bls_fp_add=False, bls_fp2_add=False, bls_fp2_sub=False, bls_fp2_neg=False, bls_fp6_add=False, bls_fp6_sub=False, bls_fp6_neg=False, bls_fp12_conjugate=False, bls_fp2_mul_nr=False, p256_mod_mul=False, secp256k1_mod_mul=False, bls_fp_mul=False, bls_fp2_mul=False, bls_fp2_square=False, bls_fp2_mul_fp=False, bls_fp_canonical=False, bls_fp_pow=False, bls_fp_from_bytes=False, bls_fp_to_bytes=False, bls_fp_sign_bit=False, bls_fp2_sign_bit=False, bls_fp2_sgn0=False, bls_fp_from_bytes64=False, bls_fp6_mul_v=False, bls_fp6_mul=False, bls_fp12_mul=False, bls_fp12_square=False, bls_fp12_mul_line=False, bls_fp12_cyclotomic_square=False, bls_fp12_cyclotomic_pow=False, bls_fp12_frobenius=False, kzg_fr_canonical=False, x25519_invert=False, x25519=False, ed25519_public_key=False):
    if receipt_path is None:
        return {}
    try:
        from hmac_equal import (AES_CORE, AES_GHASH, AES_GCM_AE, AES_GCM_AD, CHACHA, CHACHA20_POLY1305, CTR, HKDF, HMAC, KECCAK, POLY1305,
                                SHA512_INIT, X25519_CSWAP,
                                KZG_CELL_INDICES, X25519_ADD, ED25519_FE_ADD, ED25519_FE_FREEZE, X25519_SUB, ED25519_FE_SUB, BLS_FP_NEG, BLS_G1_NEG, BLS_G1_DOUBLE, BLS_G1_ADD, BLS_G1_ADD_SELECT, BLS_G1_ADD_AFFINE, BLS_G2_DOUBLE, BLS_FP_SQRT, BLS_G2_NEG, BLS_FP_SUB, BLS_FP_ADD, BLS_FP2_ADD, BLS_FP2_SUB, BLS_FP2_NEG, BLS_FP6_ADD, BLS_FP6_SUB, BLS_FP6_NEG, BLS_FP12_CONJUGATE, BLS_FP2_MUL_NR, P256_MOD_MUL, SECP256K1_MOD_MUL, BLS_FP_MUL, BLS_FP2_MUL, BLS_FP2_SQUARE, BLS_FP2_MUL_FP, BLS_FP_CANONICAL, BLS_FP_POW, BLS_FP_FROM_BYTES, BLS_FP_TO_BYTES, BLS_FP_SIGN_BIT, BLS_FP2_SIGN_BIT, BLS_FP2_SGN0, BLS_FP_FROM_BYTES64, BLS_FP6_MUL_V, BLS_FP6_MUL, BLS_FP12_MUL, BLS_FP12_SQUARE, BLS_FP12_MUL_LINE, BLS_FP12_CYCLOTOMIC_SQUARE, BLS_FP12_CYCLOTOMIC_POW, BLS_FP12_FROBENIUS, KZG_FR_CANONICAL, KZG_FR_SUB, KZG_FR_ADD, KZG_FR_MUL, KZG_FR_FROM_DIGEST, KZG_FR_INVERSE, KZG_DOMAIN, KZG_SHIFT_VALS, KZG_ROOTS_OF_UNITY, KZG_FR_POW, KZG_FR_TO_BYTES, KZG_FR_FROM_BYTES, BLS_SECRET_KEY, KZG_BLOB_TO_POLY, KZG_CHALLENGE, KZG_FR_FROM_U64, KZG_FR_NEG, KZG_BIT_REVERSAL, X25519_MUL_A24, X25519_MUL, X25519_INVERT, X25519, ED25519_PUBLIC_KEY, ED25519_FE_MUL, validate_receipt)
        proof = HMAC
        if hkdf:
            proof = HKDF
        if keccak:
            proof = KECCAK
        if chacha:
            proof = CHACHA
        if poly1305:
            proof = POLY1305
        if aead:
            proof = CHACHA20_POLY1305
        if ctr:
            proof = CTR
        if aes_core:
            proof = AES_CORE
        if aes_ghash:
            proof = AES_GHASH
        if aes_gcm_ae:
            proof = AES_GCM_AE
        if aes_gcm_ad:
            proof = AES_GCM_AD
        if sha512_init:
            proof = SHA512_INIT
        if x25519_cswap:
            proof = X25519_CSWAP
        if kzg_cell_indices:
            proof = KZG_CELL_INDICES
        if x25519_add:
            proof = X25519_ADD
        if ed25519_fe_add:
            proof = ED25519_FE_ADD
        if ed25519_fe_freeze:
            proof = ED25519_FE_FREEZE
        if x25519_sub:
            proof = X25519_SUB
        if ed25519_fe_sub:
            proof = ED25519_FE_SUB
        if bls_fp_neg:
            proof = BLS_FP_NEG
        if bls_g1_neg:
            proof = BLS_G1_NEG
        if bls_g1_double:
            proof = BLS_G1_DOUBLE
        if bls_g1_add:
            proof = BLS_G1_ADD
        if bls_g1_add_select:
            proof = BLS_G1_ADD_SELECT
        if bls_g1_add_affine:
            proof = BLS_G1_ADD_AFFINE
        if bls_g2_double:
            proof = BLS_G2_DOUBLE
        if bls_g2_neg:
            proof = BLS_G2_NEG
        if bls_fp_sub:
            proof = BLS_FP_SUB
        if bls_fp_add:
            proof = BLS_FP_ADD
        if bls_fp2_add:
            proof = BLS_FP2_ADD
        if bls_fp2_sub:
            proof = BLS_FP2_SUB
        if bls_fp2_neg:
            proof = BLS_FP2_NEG
        if bls_fp6_add:
            proof = BLS_FP6_ADD
        if bls_fp6_sub:
            proof = BLS_FP6_SUB
        if bls_fp6_neg:
            proof = BLS_FP6_NEG
        if bls_fp12_conjugate:
            proof = BLS_FP12_CONJUGATE
        if bls_fp2_mul_nr:
            proof = BLS_FP2_MUL_NR
        if p256_mod_mul:
            proof = P256_MOD_MUL
        if secp256k1_mod_mul:
            proof = SECP256K1_MOD_MUL
        if bls_fp_mul:
            proof = BLS_FP_MUL
        if bls_fp2_mul:
            proof = BLS_FP2_MUL
        if bls_fp2_square:
            proof = BLS_FP2_SQUARE
        if bls_fp2_mul_fp:
            proof = BLS_FP2_MUL_FP
        if bls_fp_canonical:
            proof = BLS_FP_CANONICAL
        if bls_fp_pow:
            proof = BLS_FP_POW
        if bls_fp_from_bytes:
            proof = BLS_FP_FROM_BYTES
        if bls_fp_to_bytes:
            proof = BLS_FP_TO_BYTES
        if bls_fp_sign_bit:
            proof = BLS_FP_SIGN_BIT
        if bls_fp2_sign_bit:
            proof = BLS_FP2_SIGN_BIT
        if bls_fp2_sgn0:
            proof = BLS_FP2_SGN0
        if bls_fp_from_bytes64:
            proof = BLS_FP_FROM_BYTES64
        if bls_fp_sqrt:
            proof = BLS_FP_SQRT
        if bls_fp6_mul_v:
            proof = BLS_FP6_MUL_V
        if bls_fp6_mul:
            proof = BLS_FP6_MUL
        if bls_fp12_mul:
            proof = BLS_FP12_MUL
        if bls_fp12_square:
            proof = BLS_FP12_SQUARE
        if bls_fp12_mul_line:
            proof = BLS_FP12_MUL_LINE
        if bls_fp12_cyclotomic_square:
            proof = BLS_FP12_CYCLOTOMIC_SQUARE
        if bls_fp12_cyclotomic_pow:
            proof = BLS_FP12_CYCLOTOMIC_POW
        if bls_fp12_frobenius:
            proof = BLS_FP12_FROBENIUS
        if kzg_fr_canonical:
            proof = KZG_FR_CANONICAL
        if kzg_fr_sub:
            proof = KZG_FR_SUB
        if kzg_fr_add:
            proof = KZG_FR_ADD
        if kzg_fr_mul:
            proof = KZG_FR_MUL
        if kzg_fr_from_digest:
            proof = KZG_FR_FROM_DIGEST
        if kzg_fr_inverse:
            proof = KZG_FR_INVERSE
        if kzg_roots_of_unity:
            proof = KZG_ROOTS_OF_UNITY
        if kzg_domain:
            proof = KZG_DOMAIN
        if kzg_shift_vals:
            proof = KZG_SHIFT_VALS
        if kzg_fr_pow:
            proof = KZG_FR_POW
        if kzg_fr_to_bytes:
            proof = KZG_FR_TO_BYTES
        if kzg_fr_from_bytes:
            proof = KZG_FR_FROM_BYTES
        if bls_secret_key:
            proof = BLS_SECRET_KEY
        if kzg_blob_to_poly:
            proof = KZG_BLOB_TO_POLY
        if kzg_challenge:
            proof = KZG_CHALLENGE
        if kzg_fr_from_u64:
            proof = KZG_FR_FROM_U64
        if kzg_fr_neg:
            proof = KZG_FR_NEG
        if kzg_bit_reversal:
            proof = KZG_BIT_REVERSAL
        if x25519_mul_a24:
            proof = X25519_MUL_A24
        if x25519_mul:
            proof = X25519_MUL
        if x25519_invert:
            proof = X25519_INVERT
        if x25519:
            proof = X25519
        if ed25519_public_key:
            proof = ED25519_PUBLIC_KEY
        if ed25519_fe_mul:
            proof = ED25519_FE_MUL
        receipt = json.loads(Path(receipt_path).read_text())
        return validate_receipt(Path(root).resolve(), Path(build_dir).resolve(), receipt, proof, sources=sources)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"{proof.name} equal receipt ignored: {error}", file=sys.stderr)
        return {}


def checked_modular_equal(receipts, build_dir, root, *, sources=None):
    from hmac_equal import MODULAR_PROOFS, validate_receipt
    claims = []
    for family, path in receipts:
        proof = MODULAR_PROOFS[family]
        try:
            result = json.loads(Path(path).read_text())
            claims.append(validate_receipt(root, Path(build_dir).resolve(), result, proof, sources=sources))
        except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
            print(f"{family} equal receipt ignored: {error}", file=sys.stderr)
    return claims


def table(function, role, results_dir, graphs, roles, equal_checked=False, x86_equal_checked=False,
          riscv64_equal_checked=False, hmac_claims=None, hkdf_claims=None, keccak_claims=None, chacha_claims=None,
          poly1305_claims=None, aead_claims=None, ctr_claims=None, aes_core_claims=None,
          sha512_init_claims=None, x25519_cswap_claims=None,
          kzg_cell_indices_claims=None, x25519_add_claims=None, ed25519_fe_add_claims=None, ed25519_fe_freeze_claims=None, x25519_sub_claims=None, ed25519_fe_sub_claims=None, modular_claims=(), x25519_mul_a24_claims=None, x25519_mul_claims=None, ed25519_fe_mul_claims=None, bls_fp_neg_claims=None, bls_g1_neg_claims=None, bls_g1_double_claims=None, bls_g1_add_claims=None, bls_g1_add_select_claims=None, bls_g1_add_affine_claims=None, bls_g2_double_claims=None, bls_fp_sqrt_claims=None, bls_g2_neg_claims=None, bls_fp_sub_claims=None, kzg_fr_sub_claims=None, kzg_fr_add_claims=None, kzg_fr_mul_claims=None, kzg_fr_from_digest_claims=None, kzg_fr_inverse_claims=None, kzg_domain_claims=None, kzg_shift_vals_claims=None, kzg_roots_of_unity_claims=None, kzg_fr_pow_claims=None, kzg_fr_to_bytes_claims=None, kzg_fr_from_bytes_claims=None, bls_secret_key_claims=None, kzg_blob_to_poly_claims=None, kzg_challenge_claims=None, kzg_fr_from_u64_claims=None, kzg_fr_neg_claims=None, kzg_bit_reversal_claims=None, aes_ghash_claims=None, aes_gcm_ae_claims=None, aes_gcm_ad_claims=None, bls_fp_add_claims=None, bls_fp2_add_claims=None, bls_fp2_sub_claims=None, bls_fp2_neg_claims=None, bls_fp6_add_claims=None, bls_fp6_sub_claims=None, bls_fp6_neg_claims=None, bls_fp12_conjugate_claims=None, bls_fp2_mul_nr_claims=None, p256_mod_mul_claims=None, secp256k1_mod_mul_claims=None, bls_fp_mul_claims=None, bls_fp2_mul_claims=None, bls_fp2_square_claims=None, bls_fp2_mul_fp_claims=None, bls_fp_canonical_claims=None, bls_fp_pow_claims=None, bls_fp_from_bytes_claims=None, bls_fp_to_bytes_claims=None, bls_fp_sign_bit_claims=None, bls_fp2_sign_bit_claims=None, bls_fp2_sgn0_claims=None, bls_fp_from_bytes64_claims=None, bls_fp6_mul_v_claims=None, bls_fp6_mul_claims=None, bls_fp12_mul_claims=None, bls_fp12_square_claims=None, bls_fp12_mul_line_claims=None, bls_fp12_cyclotomic_square_claims=None, bls_fp12_cyclotomic_pow_claims=None, bls_fp12_frobenius_claims=None, kzg_fr_canonical_claims=None, x25519_invert_claims=None, x25519_claims=None, ed25519_public_key_claims=None):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if tick(function, role, o, isa, results_dir, graphs[isa], roles) else "" for o in OSES]
        checked = {"arm64": equal_checked, "x86_64": x86_equal_checked, "riscv64": riscv64_equal_checked}[isa]
        proof = checked and function == "crypto_sha256" and all(
            cell == TICK for os_name, cell in zip(OSES, cells) if (os_name, isa) in SUPPORTED)
        target = "linux-" + isa
        linux_proof = cells[OSES.index("linux")] == TICK and any(
            function in (claims or {}).get(target, ()) for claims in (hmac_claims, hkdf_claims))
        all_targets_proof = any(all(
            cell == TICK and function in (claims or {}).get(f"{os_name}-{isa}", ())
            for os_name, cell in zip(OSES, cells) if (os_name, isa) in SUPPORTED)
            for claims in (keccak_claims, chacha_claims, poly1305_claims, aead_claims, ctr_claims, aes_core_claims,
                           sha512_init_claims, x25519_cswap_claims, kzg_cell_indices_claims, x25519_add_claims, ed25519_fe_add_claims, ed25519_fe_freeze_claims, x25519_sub_claims, ed25519_fe_sub_claims, x25519_mul_a24_claims, x25519_mul_claims, ed25519_fe_mul_claims, bls_fp_neg_claims, bls_g1_neg_claims, bls_g1_double_claims, bls_g1_add_claims, bls_g1_add_select_claims, bls_g1_add_affine_claims, bls_g2_double_claims, bls_fp_sqrt_claims, bls_g2_neg_claims, bls_fp_sub_claims, kzg_fr_sub_claims, kzg_fr_add_claims, kzg_fr_mul_claims, kzg_fr_from_digest_claims, kzg_fr_inverse_claims, kzg_domain_claims, kzg_shift_vals_claims, kzg_roots_of_unity_claims, kzg_fr_pow_claims, kzg_fr_to_bytes_claims, kzg_fr_from_bytes_claims, bls_secret_key_claims, kzg_blob_to_poly_claims, kzg_challenge_claims, kzg_fr_from_u64_claims, kzg_fr_neg_claims, kzg_bit_reversal_claims, aes_ghash_claims, aes_gcm_ae_claims, aes_gcm_ad_claims, bls_fp_add_claims, bls_fp2_add_claims, bls_fp2_sub_claims, bls_fp2_neg_claims, bls_fp6_add_claims, bls_fp6_sub_claims, bls_fp6_neg_claims, bls_fp12_conjugate_claims, bls_fp2_mul_nr_claims, p256_mod_mul_claims, secp256k1_mod_mul_claims, bls_fp_mul_claims, bls_fp2_mul_claims, bls_fp2_square_claims, bls_fp2_mul_fp_claims, bls_fp_canonical_claims, bls_fp_pow_claims, bls_fp_from_bytes_claims, bls_fp_to_bytes_claims, bls_fp_sign_bit_claims, bls_fp2_sign_bit_claims, bls_fp2_sgn0_claims, bls_fp_from_bytes64_claims, bls_fp6_mul_v_claims, bls_fp6_mul_claims, bls_fp12_mul_claims, bls_fp12_square_claims, bls_fp12_mul_line_claims, bls_fp12_cyclotomic_square_claims, bls_fp12_cyclotomic_pow_claims, bls_fp12_frobenius_claims, kzg_fr_canonical_claims, x25519_invert_claims, x25519_claims, ed25519_public_key_claims, *modular_claims))
        lines.append("| " + " | ".join([label] + cells + [TICK if proof or linux_proof or all_targets_proof else ""]) + " |")
    return "\n".join(lines)


def main(results_dir, build_dir, receipt_path=None, x86_receipt_path=None, riscv64_receipt_path=None,
         hmac_receipt_path=None, hkdf_receipt_path=None, keccak_receipt_path=None, chacha_receipt_path=None,
         poly1305_receipt_path=None, aead_receipt_path=None, ctr_receipt_path=None, aes_core_receipt_path=None,
         sha512_init_receipt_path=None, x25519_cswap_receipt_path=None,
         kzg_cell_indices_receipt_path=None, x25519_add_receipt_path=None, ed25519_fe_add_receipt_path=None, ed25519_fe_freeze_receipt_path=None, x25519_sub_receipt_path=None, ed25519_fe_sub_receipt_path=None,
         modular_receipts=(), x25519_mul_a24_receipt_path=None, x25519_mul_receipt_path=None, ed25519_fe_mul_receipt_path=None, bls_fp_neg_receipt_path=None, bls_g1_neg_receipt_path=None, bls_g1_double_receipt_path=None, bls_g1_add_receipt_path=None, bls_g1_add_select_receipt_path=None, bls_g1_add_affine_receipt_path=None, bls_g2_double_receipt_path=None, bls_fp_sqrt_receipt_path=None, bls_g2_neg_receipt_path=None, bls_fp_sub_receipt_path=None, kzg_fr_sub_receipt_path=None, kzg_fr_add_receipt_path=None, kzg_fr_mul_receipt_path=None, kzg_fr_from_digest_receipt_path=None, kzg_fr_inverse_receipt_path=None, kzg_domain_receipt_path=None, kzg_shift_vals_receipt_path=None, kzg_roots_of_unity_receipt_path=None, kzg_fr_pow_receipt_path=None, kzg_fr_to_bytes_receipt_path=None, kzg_fr_from_bytes_receipt_path=None, bls_secret_key_receipt_path=None, kzg_blob_to_poly_receipt_path=None, kzg_challenge_receipt_path=None, kzg_fr_from_u64_receipt_path=None, kzg_fr_neg_receipt_path=None, kzg_bit_reversal_receipt_path=None, aes_ghash_receipt_path=None, aes_gcm_ae_receipt_path=None, aes_gcm_ad_receipt_path=None, bls_fp_add_receipt_path=None, bls_fp2_add_receipt_path=None, bls_fp2_sub_receipt_path=None, bls_fp2_neg_receipt_path=None, bls_fp6_add_receipt_path=None, bls_fp6_sub_receipt_path=None, bls_fp6_neg_receipt_path=None, bls_fp12_conjugate_receipt_path=None, bls_fp2_mul_nr_receipt_path=None, p256_mod_mul_receipt_path=None, secp256k1_mod_mul_receipt_path=None, bls_fp_mul_receipt_path=None, bls_fp2_mul_receipt_path=None, bls_fp2_square_receipt_path=None, bls_fp2_mul_fp_receipt_path=None, bls_fp_canonical_receipt_path=None, bls_fp_pow_receipt_path=None, bls_fp_from_bytes_receipt_path=None, bls_fp_to_bytes_receipt_path=None, bls_fp_sign_bit_receipt_path=None, bls_fp2_sign_bit_receipt_path=None, bls_fp2_sgn0_receipt_path=None, bls_fp_from_bytes64_receipt_path=None, bls_fp6_mul_v_receipt_path=None, bls_fp6_mul_receipt_path=None, bls_fp12_mul_receipt_path=None, bls_fp12_square_receipt_path=None, bls_fp12_mul_line_receipt_path=None, bls_fp12_cyclotomic_square_receipt_path=None, bls_fp12_cyclotomic_pow_receipt_path=None, bls_fp12_frobenius_receipt_path=None, kzg_fr_canonical_receipt_path=None, x25519_invert_receipt_path=None, x25519_receipt_path=None, ed25519_public_key_receipt_path=None):
    from hmac_equal import ProofSources

    root = Path(__file__).resolve().parents[2]
    sources = ProofSources(root)
    checked_proof = partial(checked_hmac_equal, sources=sources)
    equal_checked = checked_equal(receipt_path, build_dir, root)
    x86_equal_checked = checked_x86_equal(x86_receipt_path, build_dir, root)
    riscv64_equal_checked = checked_riscv64_equal(riscv64_receipt_path, build_dir, root)
    hmac_claims = checked_proof(hmac_receipt_path, build_dir, root)
    hkdf_claims = {}
    if equal_checked and x86_equal_checked and riscv64_equal_checked and hmac_claims:
        hkdf_claims = checked_proof(hkdf_receipt_path, build_dir, root, hkdf=True)
    keccak_claims = checked_proof(keccak_receipt_path, build_dir, root, keccak=True)
    chacha_claims = checked_proof(chacha_receipt_path, build_dir, root, chacha=True)
    poly1305_claims = checked_proof(poly1305_receipt_path, build_dir, root, poly1305=True)
    aead_claims = {}
    if chacha_claims and poly1305_claims:
        aead_claims = checked_proof(aead_receipt_path, build_dir, root, aead=True)
    ctr_claims = checked_proof(ctr_receipt_path, build_dir, root, ctr=True)
    aes_core_claims = checked_proof(aes_core_receipt_path, build_dir, root, aes_core=True)
    aes_ghash_claims = checked_proof(aes_ghash_receipt_path, build_dir, root, aes_ghash=True)
    aes_gcm_ae_claims = checked_proof(aes_gcm_ae_receipt_path, build_dir, root, aes_gcm_ae=True)
    aes_gcm_ad_claims = checked_proof(aes_gcm_ad_receipt_path, build_dir, root, aes_gcm_ad=True)
    sha512_init_claims = checked_proof(sha512_init_receipt_path, build_dir, root, sha512_init=True)
    x25519_cswap_claims = checked_proof(x25519_cswap_receipt_path, build_dir, root, x25519_cswap=True)
    kzg_cell_indices_claims = checked_proof(kzg_cell_indices_receipt_path, build_dir, root, kzg_cell_indices=True)
    x25519_add_claims = checked_proof(x25519_add_receipt_path, build_dir, root, x25519_add=True)
    ed25519_fe_add_claims = checked_proof(ed25519_fe_add_receipt_path, build_dir, root, ed25519_fe_add=True)
    ed25519_fe_freeze_claims = checked_proof(ed25519_fe_freeze_receipt_path, build_dir, root, ed25519_fe_freeze=True)
    x25519_sub_claims = checked_proof(x25519_sub_receipt_path, build_dir, root, x25519_sub=True)
    ed25519_fe_sub_claims = checked_proof(ed25519_fe_sub_receipt_path, build_dir, root, ed25519_fe_sub=True)
    modular_claims = checked_modular_equal(modular_receipts, build_dir, root, sources=sources)
    x25519_mul_a24_claims = checked_proof(x25519_mul_a24_receipt_path, build_dir, root, x25519_mul_a24=True)
    x25519_mul_claims = checked_proof(x25519_mul_receipt_path, build_dir, root, x25519_mul=True)
    x25519_invert_claims = checked_proof(x25519_invert_receipt_path, build_dir, root, x25519_invert=True)
    x25519_claims = checked_proof(x25519_receipt_path, build_dir, root, x25519=True)
    ed25519_public_key_claims = checked_proof(ed25519_public_key_receipt_path, build_dir, root, ed25519_public_key=True)
    ed25519_fe_mul_claims = checked_proof(ed25519_fe_mul_receipt_path, build_dir, root, ed25519_fe_mul=True)
    bls_g1_neg_claims = checked_proof(bls_g1_neg_receipt_path, build_dir, root, bls_g1_neg=True)
    bls_g1_double_claims = checked_proof(bls_g1_double_receipt_path, build_dir, root, bls_g1_double=True)
    bls_g1_add_claims = checked_proof(bls_g1_add_receipt_path, build_dir, root, bls_g1_add=True)
    bls_g1_add_select_claims = checked_proof(bls_g1_add_select_receipt_path, build_dir, root, bls_g1_add_select=True)
    bls_g1_add_affine_claims = checked_proof(bls_g1_add_affine_receipt_path, build_dir, root, bls_g1_add_affine=True)
    bls_g2_double_claims = checked_proof(bls_g2_double_receipt_path, build_dir, root, bls_g2_double=True)
    bls_g2_neg_claims = checked_proof(bls_g2_neg_receipt_path, build_dir, root, bls_g2_neg=True)
    bls_fp_neg_claims = checked_proof(bls_fp_neg_receipt_path, build_dir, root, bls_fp_neg=True)
    bls_fp_sub_claims = checked_proof(bls_fp_sub_receipt_path, build_dir, root, bls_fp_sub=True)
    bls_fp_add_claims = checked_proof(bls_fp_add_receipt_path, build_dir, root, bls_fp_add=True)
    bls_fp2_add_claims = checked_proof(bls_fp2_add_receipt_path, build_dir, root, bls_fp2_add=True)
    bls_fp2_sub_claims = checked_proof(bls_fp2_sub_receipt_path, build_dir, root, bls_fp2_sub=True)
    bls_fp2_neg_claims = checked_proof(bls_fp2_neg_receipt_path, build_dir, root, bls_fp2_neg=True)
    bls_fp6_neg_claims = checked_proof(bls_fp6_neg_receipt_path, build_dir, root, bls_fp6_neg=True)
    bls_fp12_conjugate_claims = checked_proof(bls_fp12_conjugate_receipt_path, build_dir, root, bls_fp12_conjugate=True)
    bls_fp2_mul_nr_claims = checked_proof(bls_fp2_mul_nr_receipt_path, build_dir, root, bls_fp2_mul_nr=True)
    p256_mod_mul_claims = checked_proof(p256_mod_mul_receipt_path, build_dir, root, p256_mod_mul=True)
    secp256k1_mod_mul_claims = checked_proof(secp256k1_mod_mul_receipt_path, build_dir, root, secp256k1_mod_mul=True)
    bls_fp_mul_claims = checked_proof(bls_fp_mul_receipt_path, build_dir, root, bls_fp_mul=True)
    bls_fp2_mul_claims = checked_proof(bls_fp2_mul_receipt_path, build_dir, root, bls_fp2_mul=True)
    bls_fp2_square_claims = checked_proof(bls_fp2_square_receipt_path, build_dir, root, bls_fp2_square=True)
    bls_fp2_mul_fp_claims = checked_proof(bls_fp2_mul_fp_receipt_path, build_dir, root, bls_fp2_mul_fp=True)
    bls_fp_canonical_claims = checked_proof(bls_fp_canonical_receipt_path, build_dir, root, bls_fp_canonical=True)
    bls_fp_pow_claims = checked_proof(bls_fp_pow_receipt_path, build_dir, root, bls_fp_pow=True)
    bls_fp_from_bytes_claims = checked_proof(bls_fp_from_bytes_receipt_path, build_dir, root, bls_fp_from_bytes=True)
    bls_fp_to_bytes_claims = checked_proof(bls_fp_to_bytes_receipt_path, build_dir, root, bls_fp_to_bytes=True)
    bls_fp_sign_bit_claims = checked_proof(bls_fp_sign_bit_receipt_path, build_dir, root, bls_fp_sign_bit=True)
    bls_fp2_sign_bit_claims = checked_proof(bls_fp2_sign_bit_receipt_path, build_dir, root, bls_fp2_sign_bit=True)
    bls_fp2_sgn0_claims = checked_proof(bls_fp2_sgn0_receipt_path, build_dir, root, bls_fp2_sgn0=True)
    bls_fp_from_bytes64_claims = checked_proof(bls_fp_from_bytes64_receipt_path, build_dir, root, bls_fp_from_bytes64=True)
    bls_fp_sqrt_claims = checked_proof(bls_fp_sqrt_receipt_path, build_dir, root, bls_fp_sqrt=True)
    bls_fp6_mul_v_claims = checked_proof(bls_fp6_mul_v_receipt_path, build_dir, root, bls_fp6_mul_v=True)
    bls_fp6_mul_claims = checked_proof(bls_fp6_mul_receipt_path, build_dir, root, bls_fp6_mul=True)
    bls_fp12_mul_claims = checked_proof(bls_fp12_mul_receipt_path, build_dir, root, bls_fp12_mul=True)
    bls_fp12_square_claims = checked_proof(bls_fp12_square_receipt_path, build_dir, root, bls_fp12_square=True)
    bls_fp12_mul_line_claims = checked_proof(bls_fp12_mul_line_receipt_path, build_dir, root, bls_fp12_mul_line=True)
    bls_fp12_cyclotomic_square_claims = checked_proof(bls_fp12_cyclotomic_square_receipt_path, build_dir, root, bls_fp12_cyclotomic_square=True)
    bls_fp12_cyclotomic_pow_claims = checked_proof(bls_fp12_cyclotomic_pow_receipt_path, build_dir, root, bls_fp12_cyclotomic_pow=True)
    bls_fp12_frobenius_claims = checked_proof(bls_fp12_frobenius_receipt_path, build_dir, root, bls_fp12_frobenius=True)
    kzg_fr_canonical_claims = checked_proof(kzg_fr_canonical_receipt_path, build_dir, root, kzg_fr_canonical=True)
    bls_fp6_sub_claims = checked_proof(bls_fp6_sub_receipt_path, build_dir, root, bls_fp6_sub=True)
    bls_fp6_add_claims = checked_proof(bls_fp6_add_receipt_path, build_dir, root, bls_fp6_add=True)
    kzg_fr_sub_claims = checked_proof(kzg_fr_sub_receipt_path, build_dir, root, kzg_fr_sub=True)
    kzg_fr_add_claims = checked_proof(kzg_fr_add_receipt_path, build_dir, root, kzg_fr_add=True)
    kzg_fr_mul_claims = checked_proof(kzg_fr_mul_receipt_path, build_dir, root, kzg_fr_mul=True)
    kzg_fr_from_digest_claims = checked_proof(kzg_fr_from_digest_receipt_path, build_dir, root, kzg_fr_from_digest=True)
    kzg_fr_inverse_claims = checked_proof(kzg_fr_inverse_receipt_path, build_dir, root, kzg_fr_inverse=True)
    kzg_domain_claims = checked_proof(kzg_domain_receipt_path, build_dir, root, kzg_domain=True)
    kzg_shift_vals_claims = checked_proof(kzg_shift_vals_receipt_path, build_dir, root, kzg_shift_vals=True)
    kzg_roots_of_unity_claims = checked_proof(kzg_roots_of_unity_receipt_path, build_dir, root, kzg_roots_of_unity=True)
    kzg_fr_pow_claims = checked_proof(kzg_fr_pow_receipt_path, build_dir, root, kzg_fr_pow=True)
    kzg_fr_to_bytes_claims = checked_proof(kzg_fr_to_bytes_receipt_path, build_dir, root, kzg_fr_to_bytes=True)
    kzg_fr_from_bytes_claims = checked_proof(kzg_fr_from_bytes_receipt_path, build_dir, root, kzg_fr_from_bytes=True)
    bls_secret_key_claims = checked_proof(bls_secret_key_receipt_path, build_dir, root, bls_secret_key=True)
    kzg_blob_to_poly_claims = checked_proof(kzg_blob_to_poly_receipt_path, build_dir, root, kzg_blob_to_poly=True)
    kzg_challenge_claims = checked_proof(kzg_challenge_receipt_path, build_dir, root, kzg_challenge=True)
    kzg_fr_from_u64_claims = checked_proof(kzg_fr_from_u64_receipt_path, build_dir, root, kzg_fr_from_u64=True)
    kzg_fr_neg_claims = checked_proof(kzg_fr_neg_receipt_path, build_dir, root, kzg_fr_neg=True)
    kzg_bit_reversal_claims = checked_proof(kzg_bit_reversal_receipt_path, build_dir, root, kzg_bit_reversal=True)
    docs = documented()
    roles = {f: r for _, functions in docs for f, r in functions}
    graphs = {isa: callers(build_dir, isa) for isa, _ in ISAS}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, r, results_dir, graphs, roles, equal_checked, x86_equal_checked, riscv64_equal_checked, hmac_claims, hkdf_claims, keccak_claims, chacha_claims, poly1305_claims, aead_claims, ctr_claims, aes_core_claims,
                                  sha512_init_claims, x25519_cswap_claims, kzg_cell_indices_claims, x25519_add_claims, ed25519_fe_add_claims, ed25519_fe_freeze_claims, x25519_sub_claims, ed25519_fe_sub_claims, modular_claims, x25519_mul_a24_claims, x25519_mul_claims, ed25519_fe_mul_claims, bls_fp_neg_claims, bls_g1_neg_claims, bls_g1_double_claims, bls_g1_add_claims, bls_g1_add_select_claims, bls_g1_add_affine_claims, bls_g2_double_claims, bls_fp_sqrt_claims, bls_g2_neg_claims, bls_fp_sub_claims, kzg_fr_sub_claims, kzg_fr_add_claims, kzg_fr_mul_claims, kzg_fr_from_digest_claims, kzg_fr_inverse_claims, kzg_domain_claims, kzg_shift_vals_claims, kzg_roots_of_unity_claims, kzg_fr_pow_claims, kzg_fr_to_bytes_claims, kzg_fr_from_bytes_claims, bls_secret_key_claims, kzg_blob_to_poly_claims, kzg_challenge_claims, kzg_fr_from_u64_claims, kzg_fr_neg_claims, kzg_bit_reversal_claims, aes_ghash_claims, aes_gcm_ae_claims, aes_gcm_ad_claims, bls_fp_add_claims, bls_fp2_add_claims, bls_fp2_sub_claims, bls_fp2_neg_claims, bls_fp6_add_claims, bls_fp6_sub_claims, bls_fp6_neg_claims, bls_fp12_conjugate_claims, bls_fp2_mul_nr_claims, p256_mod_mul_claims, secp256k1_mod_mul_claims, bls_fp_mul_claims, bls_fp2_mul_claims, bls_fp2_square_claims, bls_fp2_mul_fp_claims, bls_fp_canonical_claims, bls_fp_pow_claims, bls_fp_from_bytes_claims, bls_fp_to_bytes_claims, bls_fp_sign_bit_claims, bls_fp2_sign_bit_claims, bls_fp2_sgn0_claims, bls_fp_from_bytes64_claims, bls_fp6_mul_v_claims, bls_fp6_mul_claims, bls_fp12_mul_claims, bls_fp12_square_claims, bls_fp12_mul_line_claims, bls_fp12_cyclotomic_square_claims, bls_fp12_cyclotomic_pow_claims, bls_fp12_frobenius_claims, kzg_fr_canonical_claims, x25519_invert_claims, x25519_claims, ed25519_public_key_claims)
                             for f, r in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


def cli(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results_dir")
    parser.add_argument("build_dir")
    parser.add_argument("arm64_receipt", nargs="?")
    parser.add_argument("--x86-equal-receipt")
    parser.add_argument("--riscv64-equal-receipt")
    parser.add_argument("--hmac-equal-receipt")
    parser.add_argument("--hkdf-equal-receipt")
    parser.add_argument("--keccak-equal-receipt")
    parser.add_argument("--chacha-equal-receipt")
    parser.add_argument("--poly1305-equal-receipt")
    parser.add_argument("--aead-equal-receipt")
    parser.add_argument("--ctr-equal-receipt")
    parser.add_argument("--aes-core-equal-receipt")
    parser.add_argument("--sha512-init-equal-receipt")
    parser.add_argument("--x25519-cswap-equal-receipt")
    parser.add_argument("--kzg-cell-indices-equal-receipt")
    parser.add_argument("--x25519-add-equal-receipt")
    parser.add_argument("--ed25519-fe-add-equal-receipt")
    parser.add_argument("--ed25519-fe-freeze-equal-receipt")
    parser.add_argument("--x25519-sub-equal-receipt")
    parser.add_argument("--ed25519-fe-sub-equal-receipt")
    parser.add_argument("--modular-equal-receipt", action="append", nargs=2,
                        metavar=("FAMILY", "PATH"), default=[])
    parser.add_argument("--x25519-mul-a24-equal-receipt")
    parser.add_argument("--x25519-mul-equal-receipt")
    parser.add_argument("--x25519-invert-equal-receipt")
    parser.add_argument("--x25519-equal-receipt")
    parser.add_argument("--ed25519-public-key-equal-receipt")
    parser.add_argument("--ed25519-fe-mul-equal-receipt")
    parser.add_argument("--bls-fp-neg-equal-receipt")
    parser.add_argument("--bls-g1-neg-equal-receipt")
    parser.add_argument("--bls-g1-double-equal-receipt")
    parser.add_argument("--bls-g1-add-equal-receipt")
    parser.add_argument("--bls-g1-add-select-equal-receipt")
    parser.add_argument("--bls-g1-add-affine-equal-receipt")
    parser.add_argument("--bls-g2-double-equal-receipt")
    parser.add_argument("--bls-g2-neg-equal-receipt")
    parser.add_argument("--bls-fp-sub-equal-receipt")
    parser.add_argument("--bls-fp-add-equal-receipt")
    parser.add_argument("--bls-fp2-add-equal-receipt")
    parser.add_argument("--bls-fp2-sub-equal-receipt")
    parser.add_argument("--bls-fp2-neg-equal-receipt")
    parser.add_argument("--bls-fp6-add-equal-receipt")
    parser.add_argument("--bls-fp6-sub-equal-receipt")
    parser.add_argument("--bls-fp6-neg-equal-receipt")
    parser.add_argument("--bls-fp12-conjugate-equal-receipt")
    parser.add_argument("--bls-fp2-mul-nr-equal-receipt")
    parser.add_argument("--p256-mod-mul-equal-receipt")
    parser.add_argument("--secp256k1-mod-mul-equal-receipt")
    parser.add_argument("--bls-fp-mul-equal-receipt")
    parser.add_argument("--bls-fp2-mul-equal-receipt")
    parser.add_argument("--bls-fp2-square-equal-receipt")
    parser.add_argument("--bls-fp2-mul-fp-equal-receipt")
    parser.add_argument("--bls-fp-canonical-equal-receipt")
    parser.add_argument("--bls-fp-pow-equal-receipt")
    parser.add_argument("--bls-fp-from-bytes-equal-receipt")
    parser.add_argument("--bls-fp-to-bytes-equal-receipt")
    parser.add_argument("--bls-fp-sign-bit-equal-receipt")
    parser.add_argument("--bls-fp2-sign-bit-equal-receipt")
    parser.add_argument("--bls-fp2-sgn0-equal-receipt")
    parser.add_argument("--bls-fp-from-bytes64-equal-receipt")
    parser.add_argument("--bls-fp-sqrt-equal-receipt")
    parser.add_argument("--bls-fp6-mul-v-equal-receipt")
    parser.add_argument("--bls-fp6-mul-equal-receipt")
    parser.add_argument("--bls-fp12-mul-equal-receipt")
    parser.add_argument("--bls-fp12-square-equal-receipt")
    parser.add_argument("--bls-fp12-mul-line-equal-receipt")
    parser.add_argument("--bls-fp12-cyclotomic-square-equal-receipt")
    parser.add_argument("--bls-fp12-cyclotomic-pow-equal-receipt")
    parser.add_argument("--bls-fp12-frobenius-equal-receipt")
    parser.add_argument("--kzg-fr-canonical-equal-receipt")
    parser.add_argument("--kzg-fr-sub-equal-receipt")
    parser.add_argument("--kzg-fr-add-equal-receipt")
    parser.add_argument("--kzg-fr-mul-equal-receipt")
    parser.add_argument("--kzg-fr-from-digest-equal-receipt")
    parser.add_argument("--kzg-fr-inverse-equal-receipt")
    parser.add_argument("--kzg-domain-equal-receipt")
    parser.add_argument("--kzg-shift-vals-equal-receipt")
    parser.add_argument("--kzg-roots-of-unity-equal-receipt")
    parser.add_argument("--kzg-fr-pow-equal-receipt")
    parser.add_argument("--kzg-fr-to-bytes-equal-receipt")
    parser.add_argument("--kzg-fr-from-bytes-equal-receipt")
    parser.add_argument("--bls-secret-key-equal-receipt")
    parser.add_argument("--kzg-blob-to-poly-equal-receipt")
    parser.add_argument("--kzg-challenge-equal-receipt")
    parser.add_argument("--kzg-fr-from-u64-equal-receipt")
    parser.add_argument("--kzg-fr-neg-equal-receipt")
    parser.add_argument("--kzg-bit-reversal-equal-receipt")
    parser.add_argument("--aes-ghash-equal-receipt")
    parser.add_argument("--aes-gcm-ae-equal-receipt")
    parser.add_argument("--aes-gcm-ad-equal-receipt")
    args = parser.parse_args(argv)
    from hmac_equal import MODULAR_PROOFS
    for family, _ in args.modular_equal_receipt:
        if family not in MODULAR_PROOFS:
            parser.error(f"unknown modular proof family: {family}")
    main(
        args.results_dir,
        args.build_dir,
        receipt_path=args.arm64_receipt,
        x86_receipt_path=args.x86_equal_receipt,
        riscv64_receipt_path=args.riscv64_equal_receipt,
        hmac_receipt_path=args.hmac_equal_receipt,
        hkdf_receipt_path=args.hkdf_equal_receipt,
        keccak_receipt_path=args.keccak_equal_receipt,
        chacha_receipt_path=args.chacha_equal_receipt,
        poly1305_receipt_path=args.poly1305_equal_receipt,
        aead_receipt_path=args.aead_equal_receipt,
        ctr_receipt_path=args.ctr_equal_receipt,
        aes_core_receipt_path=args.aes_core_equal_receipt,
        sha512_init_receipt_path=args.sha512_init_equal_receipt,
        x25519_cswap_receipt_path=args.x25519_cswap_equal_receipt,
        kzg_cell_indices_receipt_path=args.kzg_cell_indices_equal_receipt,
        x25519_add_receipt_path=args.x25519_add_equal_receipt,
        ed25519_fe_add_receipt_path=args.ed25519_fe_add_equal_receipt,
        ed25519_fe_freeze_receipt_path=args.ed25519_fe_freeze_equal_receipt,
        x25519_sub_receipt_path=args.x25519_sub_equal_receipt,
        ed25519_fe_sub_receipt_path=args.ed25519_fe_sub_equal_receipt,
        modular_receipts=args.modular_equal_receipt,
        x25519_mul_a24_receipt_path=args.x25519_mul_a24_equal_receipt,
        x25519_mul_receipt_path=args.x25519_mul_equal_receipt,
        ed25519_fe_mul_receipt_path=args.ed25519_fe_mul_equal_receipt,
        bls_fp_neg_receipt_path=args.bls_fp_neg_equal_receipt,
        bls_g1_neg_receipt_path=args.bls_g1_neg_equal_receipt,
        bls_g1_double_receipt_path=args.bls_g1_double_equal_receipt,
        bls_g1_add_receipt_path=args.bls_g1_add_equal_receipt,
        bls_g1_add_select_receipt_path=args.bls_g1_add_select_equal_receipt,
        bls_g1_add_affine_receipt_path=args.bls_g1_add_affine_equal_receipt,
        bls_g2_double_receipt_path=args.bls_g2_double_equal_receipt,
        bls_fp_sqrt_receipt_path=args.bls_fp_sqrt_equal_receipt,
        bls_g2_neg_receipt_path=args.bls_g2_neg_equal_receipt,
        bls_fp_sub_receipt_path=args.bls_fp_sub_equal_receipt,
        kzg_fr_sub_receipt_path=args.kzg_fr_sub_equal_receipt,
        kzg_fr_add_receipt_path=args.kzg_fr_add_equal_receipt,
        kzg_fr_mul_receipt_path=args.kzg_fr_mul_equal_receipt,
        kzg_fr_from_digest_receipt_path=args.kzg_fr_from_digest_equal_receipt,
        kzg_fr_inverse_receipt_path=args.kzg_fr_inverse_equal_receipt,
        kzg_domain_receipt_path=args.kzg_domain_equal_receipt,
        kzg_shift_vals_receipt_path=args.kzg_shift_vals_equal_receipt,
        kzg_roots_of_unity_receipt_path=args.kzg_roots_of_unity_equal_receipt,
        kzg_fr_pow_receipt_path=args.kzg_fr_pow_equal_receipt,
        kzg_fr_to_bytes_receipt_path=args.kzg_fr_to_bytes_equal_receipt,
        kzg_fr_from_bytes_receipt_path=args.kzg_fr_from_bytes_equal_receipt,
        bls_secret_key_receipt_path=args.bls_secret_key_equal_receipt,
        kzg_blob_to_poly_receipt_path=args.kzg_blob_to_poly_equal_receipt,
        kzg_challenge_receipt_path=args.kzg_challenge_equal_receipt,
        kzg_fr_from_u64_receipt_path=args.kzg_fr_from_u64_equal_receipt,
        kzg_fr_neg_receipt_path=args.kzg_fr_neg_equal_receipt,
        kzg_bit_reversal_receipt_path=args.kzg_bit_reversal_equal_receipt,
        aes_ghash_receipt_path=args.aes_ghash_equal_receipt,
        aes_gcm_ae_receipt_path=args.aes_gcm_ae_equal_receipt,
        aes_gcm_ad_receipt_path=args.aes_gcm_ad_equal_receipt,
        bls_fp_add_receipt_path=args.bls_fp_add_equal_receipt,
        bls_fp2_add_receipt_path=args.bls_fp2_add_equal_receipt,
        bls_fp2_sub_receipt_path=args.bls_fp2_sub_equal_receipt,
        bls_fp2_neg_receipt_path=args.bls_fp2_neg_equal_receipt,
        bls_fp6_add_receipt_path=args.bls_fp6_add_equal_receipt,
        bls_fp6_sub_receipt_path=args.bls_fp6_sub_equal_receipt,
        bls_fp6_neg_receipt_path=args.bls_fp6_neg_equal_receipt,
        bls_fp12_conjugate_receipt_path=args.bls_fp12_conjugate_equal_receipt,
        bls_fp2_mul_nr_receipt_path=args.bls_fp2_mul_nr_equal_receipt,
        p256_mod_mul_receipt_path=args.p256_mod_mul_equal_receipt,
        secp256k1_mod_mul_receipt_path=args.secp256k1_mod_mul_equal_receipt,
        bls_fp_mul_receipt_path=args.bls_fp_mul_equal_receipt,
        bls_fp2_mul_receipt_path=args.bls_fp2_mul_equal_receipt,
        bls_fp2_square_receipt_path=args.bls_fp2_square_equal_receipt,
        bls_fp2_mul_fp_receipt_path=args.bls_fp2_mul_fp_equal_receipt,
        bls_fp_canonical_receipt_path=args.bls_fp_canonical_equal_receipt,
        bls_fp_pow_receipt_path=args.bls_fp_pow_equal_receipt,
        bls_fp_from_bytes_receipt_path=args.bls_fp_from_bytes_equal_receipt,
        bls_fp_to_bytes_receipt_path=args.bls_fp_to_bytes_equal_receipt,
        bls_fp_sign_bit_receipt_path=args.bls_fp_sign_bit_equal_receipt,
        bls_fp2_sign_bit_receipt_path=args.bls_fp2_sign_bit_equal_receipt,
        bls_fp2_sgn0_receipt_path=args.bls_fp2_sgn0_equal_receipt,
        bls_fp_from_bytes64_receipt_path=args.bls_fp_from_bytes64_equal_receipt,
        bls_fp6_mul_v_receipt_path=args.bls_fp6_mul_v_equal_receipt,
        bls_fp6_mul_receipt_path=args.bls_fp6_mul_equal_receipt,
        bls_fp12_mul_receipt_path=args.bls_fp12_mul_equal_receipt,
        bls_fp12_square_receipt_path=args.bls_fp12_square_equal_receipt,
        bls_fp12_mul_line_receipt_path=args.bls_fp12_mul_line_equal_receipt,
        bls_fp12_cyclotomic_square_receipt_path=args.bls_fp12_cyclotomic_square_equal_receipt,
        bls_fp12_cyclotomic_pow_receipt_path=args.bls_fp12_cyclotomic_pow_equal_receipt,
        bls_fp12_frobenius_receipt_path=args.bls_fp12_frobenius_equal_receipt,
        kzg_fr_canonical_receipt_path=args.kzg_fr_canonical_equal_receipt,
        x25519_invert_receipt_path=args.x25519_invert_equal_receipt,
        x25519_receipt_path=args.x25519_equal_receipt,
        ed25519_public_key_receipt_path=args.ed25519_public_key_equal_receipt,
    )


if __name__ == "__main__":
    cli()

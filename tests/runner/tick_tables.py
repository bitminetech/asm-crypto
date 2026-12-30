"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR [ARM64_EQUAL_RECEIPT]
       [--x86-equal-receipt PATH] [--riscv64-equal-receipt PATH] [--hmac-equal-receipt PATH] [--hkdf-equal-receipt PATH]
       [--keccak-equal-receipt PATH] [--chacha-equal-receipt PATH] [--chacha-block-equal-receipt PATH] [--poly1305-equal-receipt PATH]
       [--aead-decrypt-equal-receipt PATH] [--aead-encrypt-equal-receipt PATH] [--ctr-equal-receipt PATH] [--aes-core-equal-receipt PATH] [--sha512-init-equal-receipt PATH] [--x25519-cswap-equal-receipt PATH]
       [--kzg-cell-indices-equal-receipt PATH] [--x25519-add-equal-receipt PATH] [--ed25519-fe-add-equal-receipt PATH] [--ed25519-fe-freeze-equal-receipt PATH] [--x25519-sub-equal-receipt PATH] [--ed25519-fe-sub-equal-receipt PATH] [--x25519-mul-a24-equal-receipt PATH] [--x25519-mul-equal-receipt PATH] [--x25519-invert-equal-receipt PATH] [--ed25519-fe-mul-equal-receipt PATH] [--bls-fp-neg-equal-receipt PATH] [--bls-g1-neg-equal-receipt PATH] [--bls-g2-neg-equal-receipt PATH] [--bls-fp-sub-equal-receipt PATH] [--bls-fp-add-equal-receipt PATH] [--bls-fp2-add-compat-equal-receipt PATH] [--bls-fp2-sub-compat-equal-receipt PATH] [--bls-fp2-mul-nr-compat-equal-receipt PATH] [--bls-fp2-neg-legacy-equal-receipt PATH] [--bls-fp2-add-equal-receipt PATH] [--bls-fp2-sub-equal-receipt PATH] [--bls-fp2-neg-equal-receipt PATH] [--bls-fp6-add-equal-receipt PATH] [--bls-fp6-sub-equal-receipt PATH] [--bls-fp6-neg-equal-receipt PATH] [--bls-fp12-conjugate-equal-receipt PATH] [--bls-fp2-mul-nr-equal-receipt PATH] [--p256-mod-mul-equal-receipt PATH] [--secp256k1-mod-mul-equal-receipt PATH] [--bls-fp-mul-equal-receipt PATH] [--bls-fp6-mul-v-equal-receipt PATH] [--kzg-fr-canonical-equal-receipt PATH] [--kzg-fr-sub-equal-receipt PATH] [--kzg-fr-add-equal-receipt PATH] [--kzg-fr-mul-equal-receipt PATH] [--kzg-fr-from-digest-equal-receipt PATH] [--kzg-fr-inverse-equal-receipt PATH] [--kzg-shift-vals-equal-receipt PATH] [--kzg-roots-of-unity-equal-receipt PATH] [--kzg-fr-pow-equal-receipt PATH] [--kzg-fr-to-bytes-equal-receipt PATH] [--kzg-fr-from-bytes-equal-receipt PATH] [--bls-secret-key-equal-receipt PATH] [--kzg-blob-to-poly-equal-receipt PATH] [--kzg-challenge-equal-receipt PATH] [--kzg-fr-from-u64-equal-receipt PATH] [--kzg-fr-neg-equal-receipt PATH] [--kzg-bit-reversal-equal-receipt PATH]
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
Each proof cell requires its current receipt and coverage of every supported
OS for that ISA. A Linux-only claim cannot qualify the other platforms.
"""

import argparse
import glob
import hashlib
import json
import os
import re
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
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
                    m = re.match(r"- Role: (L[0123])\.", line)
                    if m:
                        current[1] = m.group(1)
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def vector_outcomes(results_dir, os_name, isa):
    path = os.path.join(results_dir, f"results-{os_name}-{isa}.txt")
    if not os.path.exists(path):
        return set(), set()
    with open(path, encoding="utf-8", errors="replace") as f:
        text = f.read()
    # The file holds the output of the runner of each archive: a FAIL of either clears the tick.
    good = {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) PASS\s*$", text, re.M)}
    failed = {m.group(1) for m in re.finditer(r"^FUNCTION (\S+) FAIL\s*$", text, re.M)}
    return good - failed, failed


def passed(results_dir, os_name, isa):
    return vector_outcomes(results_dir, os_name, isa)[0]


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
    ok, failed = vector_outcomes(results_dir, os_name, isa)
    if function in failed:
        return False
    if function in ok:
        return True
    if role not in ("L0", "L1"):
        return False
    tested_by = reaching_l2(function, graph, roles)
    return bool(tested_by) and tested_by <= ok


def checked_hmac_equal(receipt_path, build_dir, root, *, sources=None, hkdf=False, keccak=False, chacha=False, chacha_block=False, poly1305=False, poly1305_init=False, poly1305_emit=False, poly1305_blocks=False, aead_decrypt=False, aead_encrypt=False, ctr=False, aes_core=False,
                       sha512_init=False, x25519_cswap=False,
                       kzg_cell_indices=False, x25519_add=False, ed25519_fe_add=False, ed25519_fe_freeze=False, x25519_sub=False, ed25519_fe_sub=False, x25519_mul_a24=False, x25519_mul=False, x25519_invert=False, ed25519_fe_mul=False, bls_fp_neg=False, bls_g1_neg=False, bls_g1_double=False, bls_g1_mul=False, bls_g1_in_subgroup=False, bls_g1_decode=False, kzg_validate_g1=False, bls_key_validate_point=False, bls_key_validate=False, bls_g1_uncompress=False, bls_g1_add=False, bls_g1_add_select=False, bls_g1_add_affine=False, bls_g2_add=False, bls_g2_double=False, bls_fp_sqrt=False, bls_g2_neg=False, bls_fp_sub=False, kzg_fr_sub=False, kzg_fr_add=False, kzg_fr_mul=False, kzg_fr_from_digest=False, kzg_fr_inverse=False, kzg_shift_vals=False, kzg_roots_of_unity=False, kzg_fr_pow=False, kzg_fr_to_bytes=False, kzg_fr_from_bytes=False, bls_secret_key=False, kzg_blob_to_poly=False, kzg_challenge=False, kzg_cell_challenge=False, kzg_fr_from_u64=False, kzg_fr_neg=False, kzg_domain=False, kzg_bit_reversal=False, aes_ghash=False, aes_gcm_ae=False, aes_gcm_ad=False, bls_fp_add=False, bls_fp2_add_compat=False, bls_fp2_sub_compat=False, bls_fp2_mul_nr_compat=False, bls_fp2_neg_legacy=False, bls_fp2_add=False, bls_fp2_sub=False, bls_fp2_neg=False, bls_fp6_add=False, bls_fp6_sub=False, bls_fp6_neg=False, bls_fp12_conjugate=False, bls_fp2_mul_nr=False, p256_mod_mul=False, secp256k1_mod_mul=False, bls_fp_mul=False, bls_fp_add_standard=False, bls_fp_mul_standard=False, bls_fp_sub_standard=False, bls_fp2_mul=False, bls_fp2_square=False, bls_fp2_mul_fp=False, bls_fp_canonical=False, bls_fp_pow=False, bls_fp_inverse=False, bls_fp2_inverse=False, bls_fp2_sqrt=False, bls_psi2=False, bls_psi=False, bls_g1_affine=False, bls_g1_compress=False, bls_g2_compress=False, bls_g2_affine=False, bls_fp6_inverse=False, bls_fp12_inverse=False, bls_fp_from_bytes=False, bls_fp_to_bytes=False, bls_fp_sign_bit=False, bls_fp2_sign_bit=False, bls_fp2_sgn0=False, bls_fp_from_bytes64=False, bls_fp6_mul_v=False, bls_fp6_mul=False, bls_fp12_mul=False, bls_fp12_square=False, bls_fp12_mul_line=False, bls_fp12_cyclotomic_square=False, bls_final_exponentiation=False, bls_swu_g=False, bls_fp12_cyclotomic_pow=False, bls_fp12_frobenius=False, kzg_fr_canonical=False, x25519=False, ed25519_scalar_mul=False, ed25519_scalar_reduce=False, ed25519_fe_pow=False, ed25519_point_encode=False, ed25519_point_double=False, ed25519_point_add=False, ed25519_point_mul=False, ed25519_point_decode=False, ed25519_public_key=False, ed25519_hash=False, ed25519_sign=False, ed25519_verify=False, ed25519_expand=False, sha512_one_shot=False, sha512_blocks=False, sha512_final=False, sha512_update=False):
    if receipt_path is None:
        return {}
    try:
        from hmac_equal import (AEAD_DECRYPT, AEAD_ENCRYPT, AES_CORE, AES_GHASH, AES_GCM_AE, AES_GCM_AD, CHACHA, CHACHA_BLOCK, CTR, HKDF, HMAC, KECCAK, POLY1305, POLY1305_INIT, POLY1305_EMIT, POLY1305_BLOCKS,
                                SHA512_INIT, X25519_CSWAP,
                                KZG_CELL_INDICES, X25519_ADD, ED25519_FE_ADD, ED25519_FE_FREEZE, X25519_SUB, ED25519_FE_SUB, BLS_FP_NEG, BLS_G1_NEG, BLS_G1_DOUBLE, BLS_G1_MUL, BLS_G1_IN_SUBGROUP, BLS_G1_DECODE, KZG_VALIDATE_G1, BLS_KEY_VALIDATE_POINT, BLS_KEY_VALIDATE, BLS_G1_UNCOMPRESS, BLS_G1_ADD, BLS_G1_ADD_SELECT, BLS_G1_ADD_AFFINE, BLS_G2_ADD, BLS_G2_DOUBLE, BLS_FP_SQRT, BLS_G2_NEG, BLS_FP_SUB, BLS_FP_ADD, BLS_FP2_ADD_COMPAT, BLS_FP2_SUB_COMPAT, BLS_FP2_MUL_NR_COMPAT, BLS_FP2_NEG_LEGACY, BLS_FP2_ADD, BLS_FP2_SUB, BLS_FP2_NEG, BLS_FP6_ADD, BLS_FP6_SUB, BLS_FP6_NEG, BLS_FP12_CONJUGATE, BLS_FP2_MUL_NR, P256_MOD_MUL, SECP256K1_MOD_MUL, BLS_FP_MUL, BLS_FP_ADD_STANDARD, BLS_FP_MUL_STANDARD, BLS_FP_SUB_STANDARD, BLS_FP2_MUL, BLS_FP2_SQUARE, BLS_FP2_MUL_FP, BLS_FP_CANONICAL, BLS_FP_POW, BLS_FP_INVERSE, BLS_FP2_INVERSE, BLS_FP2_SQRT, BLS_PSI2, BLS_PSI, BLS_G1_AFFINE, BLS_G1_COMPRESS, BLS_G2_COMPRESS, BLS_G2_AFFINE, BLS_FP6_INVERSE, BLS_FP12_INVERSE, BLS_FP_FROM_BYTES, BLS_FP_TO_BYTES, BLS_FP_SIGN_BIT, BLS_FP2_SIGN_BIT, BLS_FP2_SGN0, BLS_FP_FROM_BYTES64, BLS_FP6_MUL_V, BLS_FP6_MUL, BLS_FP12_MUL, BLS_FP12_SQUARE, BLS_FP12_MUL_LINE, BLS_FP12_CYCLOTOMIC_SQUARE, BLS_FINAL_EXPONENTIATION, BLS_SWU_G, BLS_FP12_CYCLOTOMIC_POW, BLS_FP12_FROBENIUS, KZG_FR_CANONICAL, KZG_FR_SUB, KZG_FR_ADD, KZG_FR_MUL, KZG_FR_FROM_DIGEST, KZG_FR_INVERSE, KZG_SHIFT_VALS, KZG_ROOTS_OF_UNITY, KZG_FR_POW, KZG_FR_TO_BYTES, KZG_FR_FROM_BYTES, BLS_SECRET_KEY, KZG_BLOB_TO_POLY, KZG_CHALLENGE, KZG_CELL_CHALLENGE, KZG_FR_FROM_U64, KZG_FR_NEG, KZG_DOMAIN, KZG_BIT_REVERSAL, X25519_MUL_A24, X25519_MUL, X25519_INVERT, X25519, ED25519_SCALAR_MUL, ED25519_SCALAR_REDUCE, ED25519_FE_POW, ED25519_POINT_ENCODE, ED25519_POINT_DOUBLE, ED25519_POINT_ADD, ED25519_POINT_MUL, ED25519_POINT_DECODE, ED25519_PUBLIC_KEY, ED25519_HASH, ED25519_SIGN, ED25519_VERIFY, ED25519_EXPAND, SHA512_ONE_SHOT, SHA512_BLOCKS, SHA512_FINAL, SHA512_UPDATE, ED25519_FE_MUL, validate_receipt)
        proof = HMAC
        if hkdf:
            proof = HKDF
        if keccak:
            proof = KECCAK
        if chacha:
            proof = CHACHA
        if chacha_block:
            proof = CHACHA_BLOCK
        if poly1305:
            proof = POLY1305
        if poly1305_init:
            proof = POLY1305_INIT
        if poly1305_emit:
            proof = POLY1305_EMIT
        if poly1305_blocks:
            proof = POLY1305_BLOCKS
        if aead_decrypt:
            proof = AEAD_DECRYPT
        if aead_encrypt:
            proof = AEAD_ENCRYPT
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
        if bls_g1_mul:
            proof = BLS_G1_MUL
        if bls_g1_in_subgroup:
            proof = BLS_G1_IN_SUBGROUP
        if bls_g1_decode:
            proof = BLS_G1_DECODE
        if kzg_validate_g1:
            proof = KZG_VALIDATE_G1
        if bls_key_validate_point:
            proof = BLS_KEY_VALIDATE_POINT
        if bls_key_validate:
            proof = BLS_KEY_VALIDATE
        if bls_g1_uncompress:
            proof = BLS_G1_UNCOMPRESS
        if bls_g1_add:
            proof = BLS_G1_ADD
        if bls_g1_add_select:
            proof = BLS_G1_ADD_SELECT
        if bls_g1_add_affine:
            proof = BLS_G1_ADD_AFFINE
        if bls_g2_add:
            proof = BLS_G2_ADD
        if bls_g2_double:
            proof = BLS_G2_DOUBLE
        if bls_g2_neg:
            proof = BLS_G2_NEG
        if bls_fp_sub:
            proof = BLS_FP_SUB
        if bls_fp_add:
            proof = BLS_FP_ADD
        if bls_fp2_add_compat:
            proof = BLS_FP2_ADD_COMPAT
        if bls_fp2_sub_compat:
            proof = BLS_FP2_SUB_COMPAT
        if bls_fp2_mul_nr_compat:
            proof = BLS_FP2_MUL_NR_COMPAT
        if bls_fp2_neg_legacy:
            proof = BLS_FP2_NEG_LEGACY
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
        if bls_fp_add_standard:
            proof = BLS_FP_ADD_STANDARD
        if bls_fp_mul_standard:
            proof = BLS_FP_MUL_STANDARD
        if bls_fp_sub_standard:
            proof = BLS_FP_SUB_STANDARD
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
        if bls_fp_inverse:
            proof = BLS_FP_INVERSE
        if bls_fp2_inverse:
            proof = BLS_FP2_INVERSE
        if bls_g1_affine:
            proof = BLS_G1_AFFINE
        if bls_g1_compress:
            proof = BLS_G1_COMPRESS
        if bls_g2_compress:
            proof = BLS_G2_COMPRESS
        if bls_g2_affine:
            proof = BLS_G2_AFFINE
        if bls_psi2:
            proof = BLS_PSI2
        if bls_psi:
            proof = BLS_PSI
        if bls_fp6_inverse:
            proof = BLS_FP6_INVERSE
        if bls_fp12_inverse:
            proof = BLS_FP12_INVERSE
        if bls_fp2_sqrt:
            proof = BLS_FP2_SQRT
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
        if bls_final_exponentiation:
            proof = BLS_FINAL_EXPONENTIATION
        if bls_swu_g:
            proof = BLS_SWU_G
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
        if kzg_cell_challenge:
            proof = KZG_CELL_CHALLENGE
        if kzg_fr_from_u64:
            proof = KZG_FR_FROM_U64
        if kzg_fr_neg:
            proof = KZG_FR_NEG
        if kzg_domain:
            proof = KZG_DOMAIN
        if kzg_bit_reversal:
            proof = KZG_BIT_REVERSAL
        if x25519_mul_a24:
            proof = X25519_MUL_A24
        if x25519_invert:
            proof = X25519_INVERT
        if x25519_mul:
            proof = X25519_MUL
        if x25519:
            proof = X25519
        if ed25519_scalar_mul:
            proof = ED25519_SCALAR_MUL
        if ed25519_scalar_reduce:
            proof = ED25519_SCALAR_REDUCE
        if ed25519_fe_pow:
            proof = ED25519_FE_POW
        if ed25519_point_encode:
            proof = ED25519_POINT_ENCODE
        if ed25519_point_double:
            proof = ED25519_POINT_DOUBLE
        if ed25519_point_add:
            proof = ED25519_POINT_ADD
        if ed25519_point_mul:
            proof = ED25519_POINT_MUL
        if ed25519_point_decode:
            proof = ED25519_POINT_DECODE
        if ed25519_public_key:
            proof = ED25519_PUBLIC_KEY
        if ed25519_hash:
            proof = ED25519_HASH
        if ed25519_sign:
            proof = ED25519_SIGN
        if ed25519_verify:
            proof = ED25519_VERIFY
        if ed25519_expand:
            proof = ED25519_EXPAND
        if sha512_one_shot:
            proof = SHA512_ONE_SHOT
        if sha512_blocks:
            proof = SHA512_BLOCKS
        if sha512_final:
            proof = SHA512_FINAL
        if sha512_update:
            proof = SHA512_UPDATE
        if ed25519_fe_mul:
            proof = ED25519_FE_MUL
        receipt = json.loads(Path(receipt_path).read_text())
        validated = validate_receipt(Path(root).resolve(), Path(build_dir).resolve(), receipt, proof, sources=sources)
        return validated
    except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
        print(f"{proof.name} equal receipt ignored: {error}", file=sys.stderr)
        return {}


def checked_modular_equal(receipts, build_dir, root, *, sources=None):
    from concurrent.futures import ThreadPoolExecutor
    from hmac_equal import MODULAR_PROOFS, validate_receipt
    resolved_build = Path(build_dir).resolve()
    items = list(receipts)
    if not items:
        return []

    def check_one(item):
        family, path = item
        proof = MODULAR_PROOFS[family]
        try:
            result = json.loads(Path(path).read_text())
            return family, validate_receipt(root, resolved_build, result, proof, sources=sources), None
        except (OSError, ValueError, TypeError, KeyError, subprocess.CalledProcessError) as error:
            return family, None, error

    claims = []
    with ThreadPoolExecutor(max_workers=4) as executor:
        for family, claim, error in executor.map(check_one, items):
            if error is not None:
                print(f"{family} equal receipt ignored: {error}", file=sys.stderr)
            else:
                claims.append(claim)
    return claims


def table(function, role, results_dir, graphs, roles, equal_checked=False, x86_equal_checked=False,
          riscv64_equal_checked=False, hmac_claims=None, hkdf_claims=None, keccak_claims=None, chacha_claims=None, chacha_block_claims=None,
          poly1305_claims=None, poly1305_init_claims=None, poly1305_emit_claims=None, poly1305_blocks_claims=None, aead_decrypt_claims=None, aead_encrypt_claims=None, ctr_claims=None, aes_core_claims=None,
          sha512_init_claims=None, x25519_cswap_claims=None,
          kzg_cell_indices_claims=None, x25519_add_claims=None, ed25519_fe_add_claims=None, ed25519_fe_freeze_claims=None, x25519_sub_claims=None, ed25519_fe_sub_claims=None, modular_claims=(), x25519_mul_a24_claims=None, x25519_mul_claims=None, x25519_invert_claims=None, ed25519_fe_mul_claims=None, bls_fp_neg_claims=None, bls_g1_neg_claims=None, bls_g1_double_claims=None, bls_g1_mul_claims=None, bls_g1_in_subgroup_claims=None, bls_g1_decode_claims=None, kzg_validate_g1_claims=None, bls_key_validate_point_claims=None, bls_key_validate_claims=None, bls_g1_uncompress_claims=None, bls_g1_add_claims=None, bls_g1_add_select_claims=None, bls_g1_add_affine_claims=None, bls_g2_add_claims=None, bls_g2_double_claims=None, bls_fp_sqrt_claims=None, bls_g2_neg_claims=None, bls_fp_sub_claims=None, kzg_fr_sub_claims=None, kzg_fr_add_claims=None, kzg_fr_mul_claims=None, kzg_fr_from_digest_claims=None, kzg_fr_inverse_claims=None, kzg_shift_vals_claims=None, kzg_roots_of_unity_claims=None, kzg_fr_pow_claims=None, kzg_fr_to_bytes_claims=None, kzg_fr_from_bytes_claims=None, bls_secret_key_claims=None, kzg_blob_to_poly_claims=None, kzg_challenge_claims=None, kzg_cell_challenge_claims=None, kzg_fr_from_u64_claims=None, kzg_fr_neg_claims=None, kzg_domain_claims=None, kzg_bit_reversal_claims=None, aes_ghash_claims=None, aes_gcm_ae_claims=None, aes_gcm_ad_claims=None, bls_fp_add_claims=None, bls_fp2_add_compat_claims=None, bls_fp2_sub_compat_claims=None, bls_fp2_mul_nr_compat_claims=None, bls_fp2_neg_legacy_claims=None, bls_fp2_add_claims=None, bls_fp2_sub_claims=None, bls_fp2_neg_claims=None, bls_fp6_add_claims=None, bls_fp6_sub_claims=None, bls_fp6_neg_claims=None, bls_fp12_conjugate_claims=None, bls_fp2_mul_nr_claims=None, p256_mod_mul_claims=None, secp256k1_mod_mul_claims=None, bls_fp_mul_claims=None, bls_fp_add_standard_claims=None, bls_fp_mul_standard_claims=None, bls_fp_sub_standard_claims=None, bls_fp2_mul_claims=None, bls_fp2_square_claims=None, bls_fp2_mul_fp_claims=None, bls_fp_canonical_claims=None, bls_fp_pow_claims=None, bls_fp_inverse_claims=None, bls_fp2_inverse_claims=None, bls_fp2_sqrt_claims=None, bls_psi2_claims=None, bls_psi_claims=None, bls_g1_affine_claims=None, bls_g1_compress_claims=None, bls_g2_compress_claims=None, bls_g2_affine_claims=None, bls_fp6_inverse_claims=None, bls_fp12_inverse_claims=None, bls_fp_from_bytes_claims=None, bls_fp_to_bytes_claims=None, bls_fp_sign_bit_claims=None, bls_fp2_sign_bit_claims=None, bls_fp2_sgn0_claims=None, bls_fp_from_bytes64_claims=None, bls_fp6_mul_v_claims=None, bls_fp6_mul_claims=None, bls_fp12_mul_claims=None, bls_fp12_square_claims=None, bls_fp12_mul_line_claims=None, bls_fp12_cyclotomic_square_claims=None, bls_final_exponentiation_claims=None, bls_swu_g_claims=None, bls_fp12_cyclotomic_pow_claims=None, bls_fp12_frobenius_claims=None, kzg_fr_canonical_claims=None, x25519_claims=None, ed25519_scalar_mul_claims=None, ed25519_scalar_reduce_claims=None, ed25519_fe_pow_claims=None, ed25519_point_encode_claims=None, ed25519_point_double_claims=None, ed25519_point_add_claims=None, ed25519_point_mul_claims=None, ed25519_point_decode_claims=None, ed25519_public_key_claims=None, ed25519_hash_claims=None, ed25519_sign_claims=None, ed25519_verify_claims=None, ed25519_expand_claims=None, sha512_one_shot_claims=None, sha512_blocks_claims=None, sha512_final_claims=None, sha512_update_claims=None, sha256_all_profiles=False, hmac_key_all_profiles=False, hmac_finish_all_profiles=False, hmac_entry_all_profiles=False, hkdf_extract_all_profiles=False, hkdf_expand_all_profiles=False, aes128_sbox_all_profiles=False, aes128_bitslice_all_profiles=False, aes128_mix_all_profiles=False, aes128_encrypt4_all_profiles=False, aes128_expand_all_profiles=False):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if tick(function, role, o, isa, results_dir, graphs[isa], roles) else "" for o in OSES]
        all_profiles_checked = {"crypto_sha256": sha256_all_profiles, "crypto_hmac_key": hmac_key_all_profiles,
                                "crypto_hmac_finish": hmac_finish_all_profiles, "crypto_hmac_sha256": hmac_entry_all_profiles,
                                "crypto_hkdf_extract": hkdf_extract_all_profiles,
                                "crypto_hkdf_expand": hkdf_expand_all_profiles,
                                "crypto_aes128_sbox": aes128_sbox_all_profiles,
                                "crypto_aes128_bitslice": aes128_bitslice_all_profiles,
                                "crypto_aes128_mix": aes128_mix_all_profiles,
                                "crypto_aes128_encrypt4": aes128_encrypt4_all_profiles, "crypto_aes128_expand": aes128_expand_all_profiles}
        proof = all_profiles_checked.get(function, False) and all(
            cell == TICK for os_name, cell in zip(OSES, cells) if (os_name, isa) in SUPPORTED)
        all_targets_proof = any(all(
            cell == TICK and function in (claims or {}).get(f"{os_name}-{isa}", ())
            for os_name, cell in zip(OSES, cells) if (os_name, isa) in SUPPORTED)
            for claims in (keccak_claims, chacha_claims, chacha_block_claims, poly1305_claims, poly1305_init_claims, poly1305_emit_claims, poly1305_blocks_claims, aead_decrypt_claims, aead_encrypt_claims, ctr_claims, aes_core_claims,
                           sha512_init_claims, x25519_cswap_claims, kzg_cell_indices_claims, x25519_add_claims, ed25519_fe_add_claims, ed25519_fe_freeze_claims, x25519_sub_claims, ed25519_fe_sub_claims, x25519_mul_a24_claims, x25519_mul_claims, x25519_invert_claims, ed25519_fe_mul_claims, bls_fp_neg_claims, bls_g1_neg_claims, bls_g1_double_claims, bls_g1_mul_claims, bls_g1_in_subgroup_claims, bls_g1_decode_claims, kzg_validate_g1_claims, bls_key_validate_point_claims, bls_key_validate_claims, bls_g1_uncompress_claims, bls_g1_add_claims, bls_g1_add_select_claims, bls_g1_add_affine_claims, bls_g2_add_claims, bls_g2_double_claims, bls_fp_sqrt_claims, bls_g2_neg_claims, bls_fp_sub_claims, kzg_fr_sub_claims, kzg_fr_add_claims, kzg_fr_mul_claims, kzg_fr_from_digest_claims, kzg_fr_inverse_claims, kzg_shift_vals_claims, kzg_roots_of_unity_claims, kzg_fr_pow_claims, kzg_fr_to_bytes_claims, kzg_fr_from_bytes_claims, bls_secret_key_claims, kzg_blob_to_poly_claims, kzg_challenge_claims, kzg_cell_challenge_claims, kzg_fr_from_u64_claims, kzg_fr_neg_claims, kzg_domain_claims, kzg_bit_reversal_claims, aes_ghash_claims, aes_gcm_ae_claims, aes_gcm_ad_claims, bls_fp_add_claims, bls_fp2_add_compat_claims, bls_fp2_sub_compat_claims, bls_fp2_mul_nr_compat_claims, bls_fp2_neg_legacy_claims, bls_fp2_add_claims, bls_fp2_sub_claims, bls_fp2_neg_claims, bls_fp6_add_claims, bls_fp6_sub_claims, bls_fp6_neg_claims, bls_fp12_conjugate_claims, bls_fp2_mul_nr_claims, p256_mod_mul_claims, secp256k1_mod_mul_claims, bls_fp_mul_claims, bls_fp_add_standard_claims, bls_fp_mul_standard_claims, bls_fp_sub_standard_claims, bls_fp2_mul_claims, bls_fp2_square_claims, bls_fp2_mul_fp_claims, bls_fp_canonical_claims, bls_fp_pow_claims, bls_fp_inverse_claims, bls_fp2_inverse_claims, bls_fp2_sqrt_claims, bls_psi2_claims, bls_psi_claims, bls_g1_affine_claims, bls_g1_compress_claims, bls_g2_compress_claims, bls_g2_affine_claims, bls_fp6_inverse_claims, bls_fp12_inverse_claims, bls_fp_from_bytes_claims, bls_fp_to_bytes_claims, bls_fp_sign_bit_claims, bls_fp2_sign_bit_claims, bls_fp2_sgn0_claims, bls_fp_from_bytes64_claims, bls_fp6_mul_v_claims, bls_fp6_mul_claims, bls_fp12_mul_claims, bls_fp12_square_claims, bls_fp12_mul_line_claims, bls_fp12_cyclotomic_square_claims, bls_final_exponentiation_claims, bls_swu_g_claims, bls_fp12_cyclotomic_pow_claims, bls_fp12_frobenius_claims, kzg_fr_canonical_claims, x25519_claims, ed25519_scalar_mul_claims, ed25519_scalar_reduce_claims, ed25519_fe_pow_claims, ed25519_point_encode_claims, ed25519_point_double_claims, ed25519_point_add_claims, ed25519_point_mul_claims, ed25519_point_decode_claims, ed25519_public_key_claims, ed25519_hash_claims, ed25519_sign_claims, ed25519_verify_claims, ed25519_expand_claims, sha512_one_shot_claims, sha512_blocks_claims, sha512_final_claims, sha512_update_claims, *modular_claims))
        # Dedicated all-profile receipts supersede legacy group receipts.
        verified = proof if function in all_profiles_checked else all_targets_proof
        lines.append("| " + " | ".join([label] + cells + [TICK if verified else ""]) + " |")
    return "\n".join(lines)


def with_aead_callees(verified_profiles, claims):
    """Retain a profile only when every nested function has a checked claim."""
    callees = {
        "chacha_block_claims": "crypto_chacha20_block",
        "chacha_claims": "crypto_chacha20_xor",
        "poly1305_claims": "crypto_poly1305_mac",
        "poly1305_init_claims": "crypto_poly1305_init",
        "poly1305_blocks_claims": "crypto_poly1305_blocks",
        "poly1305_emit_claims": "crypto_poly1305_emit",
    }
    return {target: verified for target, verified in verified_profiles.items() if all(
        callee in claims[family].get(target, ()) for family, callee in callees.items()
    )}


def main(results_dir, build_dir, receipt_path=None, x86_receipt_path=None, riscv64_receipt_path=None,
         hmac_receipt_path=None, hkdf_receipt_path=None, keccak_receipt_path=None, chacha_receipt_path=None, chacha_block_receipt_path=None,
         poly1305_receipt_path=None, poly1305_init_receipt_path=None, poly1305_emit_receipt_path=None, poly1305_blocks_receipt_path=None, aead_decrypt_receipt_path=None, aead_encrypt_receipt_path=None, ctr_receipt_path=None, aes_core_receipt_path=None,
         sha512_init_receipt_path=None, x25519_cswap_receipt_path=None,
         kzg_cell_indices_receipt_path=None, x25519_add_receipt_path=None, ed25519_fe_add_receipt_path=None, ed25519_fe_freeze_receipt_path=None, x25519_sub_receipt_path=None, ed25519_fe_sub_receipt_path=None,
         modular_receipts=(), x25519_mul_a24_receipt_path=None, x25519_mul_receipt_path=None, x25519_invert_receipt_path=None, ed25519_fe_mul_receipt_path=None, bls_fp_neg_receipt_path=None, bls_g1_neg_receipt_path=None, bls_g1_double_receipt_path=None, bls_g1_mul_receipt_path=None, bls_g1_in_subgroup_receipt_path=None, bls_g1_decode_receipt_path=None, kzg_validate_g1_receipt_path=None, bls_key_validate_point_receipt_path=None, bls_key_validate_receipt_path=None, bls_g1_uncompress_receipt_path=None, bls_g1_add_receipt_path=None, bls_g1_add_select_receipt_path=None, bls_g1_add_affine_receipt_path=None, bls_g2_add_receipt_path=None, bls_g2_double_receipt_path=None, bls_fp_sqrt_receipt_path=None, bls_g2_neg_receipt_path=None, bls_fp_sub_receipt_path=None, kzg_fr_sub_receipt_path=None, kzg_fr_add_receipt_path=None, kzg_fr_mul_receipt_path=None, kzg_fr_from_digest_receipt_path=None, kzg_fr_inverse_receipt_path=None, kzg_shift_vals_receipt_path=None, kzg_roots_of_unity_receipt_path=None, kzg_fr_pow_receipt_path=None, kzg_fr_to_bytes_receipt_path=None, kzg_fr_from_bytes_receipt_path=None, bls_secret_key_receipt_path=None, kzg_blob_to_poly_receipt_path=None, kzg_challenge_receipt_path=None, kzg_cell_challenge_receipt_path=None, kzg_fr_from_u64_receipt_path=None, kzg_fr_neg_receipt_path=None, kzg_domain_receipt_path=None, kzg_bit_reversal_receipt_path=None, aes_ghash_receipt_path=None, aes_gcm_ae_receipt_path=None, aes_gcm_ad_receipt_path=None, bls_fp_add_receipt_path=None, bls_fp2_add_compat_receipt_path=None, bls_fp2_sub_compat_receipt_path=None, bls_fp2_mul_nr_compat_receipt_path=None, bls_fp2_neg_legacy_receipt_path=None, bls_fp2_add_receipt_path=None, bls_fp2_sub_receipt_path=None, bls_fp2_neg_receipt_path=None, bls_fp6_add_receipt_path=None, bls_fp6_sub_receipt_path=None, bls_fp6_neg_receipt_path=None, bls_fp12_conjugate_receipt_path=None, bls_fp2_mul_nr_receipt_path=None, p256_mod_mul_receipt_path=None, secp256k1_mod_mul_receipt_path=None, bls_fp_mul_receipt_path=None, bls_fp_add_standard_receipt_path=None, bls_fp_mul_standard_receipt_path=None, bls_fp_sub_standard_receipt_path=None, bls_fp2_mul_receipt_path=None, bls_fp2_square_receipt_path=None, bls_fp2_mul_fp_receipt_path=None, bls_fp_canonical_receipt_path=None, bls_fp_pow_receipt_path=None, bls_fp_inverse_receipt_path=None, bls_fp2_inverse_receipt_path=None, bls_fp2_sqrt_receipt_path=None, bls_psi2_receipt_path=None, bls_psi_receipt_path=None, bls_g1_affine_receipt_path=None, bls_g1_compress_receipt_path=None, bls_g2_compress_receipt_path=None, bls_g2_affine_receipt_path=None, bls_fp6_inverse_receipt_path=None, bls_fp12_inverse_receipt_path=None, bls_fp_from_bytes_receipt_path=None, bls_fp_to_bytes_receipt_path=None, bls_fp_sign_bit_receipt_path=None, bls_fp2_sign_bit_receipt_path=None, bls_fp2_sgn0_receipt_path=None, bls_fp_from_bytes64_receipt_path=None, bls_fp6_mul_v_receipt_path=None, bls_fp6_mul_receipt_path=None, bls_fp12_mul_receipt_path=None, bls_fp12_square_receipt_path=None, bls_fp12_mul_line_receipt_path=None, bls_fp12_cyclotomic_square_receipt_path=None, bls_final_exponentiation_receipt_path=None, bls_swu_g_receipt_path=None, bls_fp12_cyclotomic_pow_receipt_path=None, bls_fp12_frobenius_receipt_path=None, kzg_fr_canonical_receipt_path=None, x25519_receipt_path=None, ed25519_scalar_mul_receipt_path=None, ed25519_scalar_reduce_receipt_path=None, ed25519_fe_pow_receipt_path=None, ed25519_point_encode_receipt_path=None, ed25519_point_double_receipt_path=None, ed25519_point_add_receipt_path=None, ed25519_point_mul_receipt_path=None, ed25519_point_decode_receipt_path=None, ed25519_public_key_receipt_path=None, ed25519_hash_receipt_path=None, ed25519_sign_receipt_path=None, ed25519_verify_receipt_path=None, ed25519_expand_receipt_path=None, sha512_one_shot_receipt_path=None, sha512_blocks_receipt_path=None, sha512_final_receipt_path=None, sha512_update_receipt_path=None, sha256_receipt_path=None, hmac_key_receipt_path=None, hmac_finish_receipt_path=None, hmac_entry_receipt_path=None, hkdf_extract_receipt_path=None, hkdf_expand_receipt_path=None, aes128_sbox_receipt_path=None, aes128_bitslice_receipt_path=None, aes128_mix_receipt_path=None, aes128_encrypt4_receipt_path=None, aes128_expand_receipt_path=None):
    from hmac_equal import ProofSources

    root = Path(__file__).resolve().parents[2]
    sources = ProofSources(root)
    receipt_paths = {
        'keccak': keccak_receipt_path,
        'chacha': chacha_receipt_path,
        'chacha_block': chacha_block_receipt_path,
        'poly1305': poly1305_receipt_path,
        'poly1305_init': poly1305_init_receipt_path,
        'poly1305_emit': poly1305_emit_receipt_path,
        'poly1305_blocks': poly1305_blocks_receipt_path,
        'ctr': ctr_receipt_path,
        'aes_core': aes_core_receipt_path,
        'aes_ghash': aes_ghash_receipt_path,
        'aes_gcm_ae': aes_gcm_ae_receipt_path,
        'aes_gcm_ad': aes_gcm_ad_receipt_path,
        'sha512_init': sha512_init_receipt_path,
        'x25519_cswap': x25519_cswap_receipt_path,
        'kzg_cell_indices': kzg_cell_indices_receipt_path,
        'x25519_add': x25519_add_receipt_path,
        'ed25519_fe_add': ed25519_fe_add_receipt_path,
        'ed25519_fe_freeze': ed25519_fe_freeze_receipt_path,
        'x25519_sub': x25519_sub_receipt_path,
        'ed25519_fe_sub': ed25519_fe_sub_receipt_path,
        'x25519_mul_a24': x25519_mul_a24_receipt_path,
        'x25519_mul': x25519_mul_receipt_path,
        'x25519_invert': x25519_invert_receipt_path,
        'x25519': x25519_receipt_path,
        'ed25519_scalar_mul': ed25519_scalar_mul_receipt_path,
        'ed25519_scalar_reduce': ed25519_scalar_reduce_receipt_path,
        'ed25519_fe_pow': ed25519_fe_pow_receipt_path,
        'ed25519_point_encode': ed25519_point_encode_receipt_path,
        'ed25519_point_double': ed25519_point_double_receipt_path,
        'ed25519_point_add': ed25519_point_add_receipt_path,
        'ed25519_point_mul': ed25519_point_mul_receipt_path,
        'ed25519_point_decode': ed25519_point_decode_receipt_path,
        'ed25519_public_key': ed25519_public_key_receipt_path,
        'ed25519_hash': ed25519_hash_receipt_path,
        'ed25519_sign': ed25519_sign_receipt_path,
        'ed25519_verify': ed25519_verify_receipt_path,
        'ed25519_expand': ed25519_expand_receipt_path,
        'sha512_one_shot': sha512_one_shot_receipt_path,
        'sha512_blocks': sha512_blocks_receipt_path,
        'sha512_final': sha512_final_receipt_path,
        'sha512_update': sha512_update_receipt_path,
        'ed25519_fe_mul': ed25519_fe_mul_receipt_path,
        'bls_g1_neg': bls_g1_neg_receipt_path,
        'bls_g1_double': bls_g1_double_receipt_path,
        'bls_g1_mul': bls_g1_mul_receipt_path,
        'bls_g1_in_subgroup': bls_g1_in_subgroup_receipt_path,
        'bls_g1_decode': bls_g1_decode_receipt_path,
        'kzg_validate_g1': kzg_validate_g1_receipt_path,
        'bls_key_validate_point': bls_key_validate_point_receipt_path,
        'bls_key_validate': bls_key_validate_receipt_path,
        'bls_g1_uncompress': bls_g1_uncompress_receipt_path,
        'bls_g1_add': bls_g1_add_receipt_path,
        'bls_g1_add_select': bls_g1_add_select_receipt_path,
        'bls_g1_add_affine': bls_g1_add_affine_receipt_path,
        'bls_g2_add': bls_g2_add_receipt_path,
        'bls_g2_double': bls_g2_double_receipt_path,
        'bls_g2_neg': bls_g2_neg_receipt_path,
        'bls_fp_neg': bls_fp_neg_receipt_path,
        'bls_fp_sub': bls_fp_sub_receipt_path,
        'bls_fp_add': bls_fp_add_receipt_path,
        'bls_fp2_add_compat': bls_fp2_add_compat_receipt_path,
        'bls_fp2_sub_compat': bls_fp2_sub_compat_receipt_path,
        'bls_fp2_mul_nr_compat': bls_fp2_mul_nr_compat_receipt_path,
        'bls_fp2_neg_legacy': bls_fp2_neg_legacy_receipt_path,
        'bls_fp2_add': bls_fp2_add_receipt_path,
        'bls_fp2_sub': bls_fp2_sub_receipt_path,
        'bls_fp2_neg': bls_fp2_neg_receipt_path,
        'bls_fp6_neg': bls_fp6_neg_receipt_path,
        'bls_fp12_conjugate': bls_fp12_conjugate_receipt_path,
        'bls_fp2_mul_nr': bls_fp2_mul_nr_receipt_path,
        'p256_mod_mul': p256_mod_mul_receipt_path,
        'secp256k1_mod_mul': secp256k1_mod_mul_receipt_path,
        'bls_fp_mul': bls_fp_mul_receipt_path,
        'bls_fp_add_standard': bls_fp_add_standard_receipt_path,
        'bls_fp_mul_standard': bls_fp_mul_standard_receipt_path,
        'bls_fp_sub_standard': bls_fp_sub_standard_receipt_path,
        'bls_fp2_mul': bls_fp2_mul_receipt_path,
        'bls_fp2_square': bls_fp2_square_receipt_path,
        'bls_fp2_mul_fp': bls_fp2_mul_fp_receipt_path,
        'bls_fp_canonical': bls_fp_canonical_receipt_path,
        'bls_fp_pow': bls_fp_pow_receipt_path,
        'bls_fp_inverse': bls_fp_inverse_receipt_path,
        'bls_fp2_inverse': bls_fp2_inverse_receipt_path,
        'bls_g1_affine': bls_g1_affine_receipt_path,
        'bls_g1_compress': bls_g1_compress_receipt_path,
        'bls_g2_compress': bls_g2_compress_receipt_path,
        'bls_g2_affine': bls_g2_affine_receipt_path,
        'bls_psi2': bls_psi2_receipt_path,
        'bls_psi': bls_psi_receipt_path,
        'bls_fp6_inverse': bls_fp6_inverse_receipt_path,
        'bls_fp12_inverse': bls_fp12_inverse_receipt_path,
        'bls_fp2_sqrt': bls_fp2_sqrt_receipt_path,
        'bls_fp_from_bytes': bls_fp_from_bytes_receipt_path,
        'bls_fp_to_bytes': bls_fp_to_bytes_receipt_path,
        'bls_fp_sign_bit': bls_fp_sign_bit_receipt_path,
        'bls_fp2_sign_bit': bls_fp2_sign_bit_receipt_path,
        'bls_fp2_sgn0': bls_fp2_sgn0_receipt_path,
        'bls_fp_from_bytes64': bls_fp_from_bytes64_receipt_path,
        'bls_fp_sqrt': bls_fp_sqrt_receipt_path,
        'bls_fp6_mul_v': bls_fp6_mul_v_receipt_path,
        'bls_fp6_mul': bls_fp6_mul_receipt_path,
        'bls_fp12_mul': bls_fp12_mul_receipt_path,
        'bls_fp12_square': bls_fp12_square_receipt_path,
        'bls_fp12_mul_line': bls_fp12_mul_line_receipt_path,
        'bls_fp12_cyclotomic_square': bls_fp12_cyclotomic_square_receipt_path,
        'bls_final_exponentiation': bls_final_exponentiation_receipt_path,
        'bls_swu_g': bls_swu_g_receipt_path,
        'bls_fp12_cyclotomic_pow': bls_fp12_cyclotomic_pow_receipt_path,
        'bls_fp12_frobenius': bls_fp12_frobenius_receipt_path,
        'kzg_fr_canonical': kzg_fr_canonical_receipt_path,
        'bls_fp6_sub': bls_fp6_sub_receipt_path,
        'bls_fp6_add': bls_fp6_add_receipt_path,
        'kzg_fr_sub': kzg_fr_sub_receipt_path,
        'kzg_fr_add': kzg_fr_add_receipt_path,
        'kzg_fr_mul': kzg_fr_mul_receipt_path,
        'kzg_fr_from_digest': kzg_fr_from_digest_receipt_path,
        'kzg_fr_inverse': kzg_fr_inverse_receipt_path,
        'kzg_shift_vals': kzg_shift_vals_receipt_path,
        'kzg_roots_of_unity': kzg_roots_of_unity_receipt_path,
        'kzg_fr_pow': kzg_fr_pow_receipt_path,
        'kzg_fr_to_bytes': kzg_fr_to_bytes_receipt_path,
        'kzg_fr_from_bytes': kzg_fr_from_bytes_receipt_path,
        'bls_secret_key': bls_secret_key_receipt_path,
        'kzg_blob_to_poly': kzg_blob_to_poly_receipt_path,
        'kzg_challenge': kzg_challenge_receipt_path,
        'kzg_cell_challenge': kzg_cell_challenge_receipt_path,
        'kzg_fr_from_u64': kzg_fr_from_u64_receipt_path,
        'kzg_fr_neg': kzg_fr_neg_receipt_path,
        'kzg_domain': kzg_domain_receipt_path,
        'kzg_bit_reversal': kzg_bit_reversal_receipt_path,
    }
    with ThreadPoolExecutor(max_workers=4) as executor:
        legacy_checks = [
            executor.submit(check, path, build_dir, root)
            for check, path in (
                (checked_equal, receipt_path),
                (checked_x86_equal, x86_receipt_path),
                (checked_riscv64_equal, riscv64_receipt_path),
            )
        ]
        hmac = executor.submit(checked_hmac_equal, hmac_receipt_path, build_dir, root, sources=sources)
        modular = executor.submit(checked_modular_equal, modular_receipts, build_dir, root, sources=sources)
        proofs = {
            family: executor.submit(checked_hmac_equal, path, build_dir, root, sources=sources, **{family: True})
            for family, path in receipt_paths.items()
        }

        equal_checked, x86_equal_checked, riscv64_equal_checked = (check.result() for check in legacy_checks)
        hmac_claims = hmac.result()
        hkdf = None
        if equal_checked and x86_equal_checked and riscv64_equal_checked and hmac_claims:
            hkdf = executor.submit(checked_hmac_equal, hkdf_receipt_path, build_dir, root, sources=sources, hkdf=True)
        claims = {f"{family}_claims": check.result() for family, check in proofs.items()}
        if not all(claims[callee] for callee in ("poly1305_init_claims", "poly1305_blocks_claims", "poly1305_emit_claims")):
            claims["poly1305_claims"] = {}
        if not claims["chacha_block_claims"]:
            claims["chacha_claims"] = {}
        aead_encrypt = None
        aead_decrypt = None
        if claims["chacha_claims"] and claims["poly1305_claims"]:
            aead_decrypt = executor.submit(checked_hmac_equal, aead_decrypt_receipt_path, build_dir, root, sources=sources, aead_decrypt=True)
            aead_encrypt = executor.submit(checked_hmac_equal, aead_encrypt_receipt_path, build_dir, root,
                                           sources=sources, aead_encrypt=True)
        encryption = aead_encrypt.result() if aead_encrypt else {}
        decryption = aead_decrypt.result() if aead_decrypt else {}
        encryption = with_aead_callees(encryption, claims)
        decryption = with_aead_callees(decryption, claims)
        claims.update(
            hmac_claims=hmac_claims,
            hkdf_claims=hkdf.result() if hkdf else {},
            aead_decrypt_claims=decryption,
            aead_encrypt_claims=encryption,
            modular_claims=modular.result(),
        )
    sha256_all_profiles = False
    if sha256_receipt_path is not None:
        from sha256_equal import validate_receipt
        try:
            validate_receipt(root, Path(build_dir).resolve(), json.loads(Path(sha256_receipt_path).read_text()))
            sha256_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"sha256 equal receipt ignored: {error}", file=sys.stderr)

    hmac_key_all_profiles = False
    if hmac_key_receipt_path is not None:
        from hmac_key_equal import validate_receipt as validate_hmac_key_receipt
        try:
            validate_hmac_key_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(hmac_key_receipt_path).read_text()))
            hmac_key_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"HMAC key equal receipt ignored: {error}", file=sys.stderr)

    hmac_finish_all_profiles = False
    if hmac_finish_receipt_path is not None:
        from hmac_finish_equal import validate_receipt as validate_hmac_finish_receipt
        try:
            validate_hmac_finish_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(hmac_finish_receipt_path).read_text()))
            hmac_finish_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"HMAC finish equal receipt ignored: {error}", file=sys.stderr)

    hmac_entry_all_profiles = False
    if hmac_entry_receipt_path is not None:
        from hmac_entry_equal import validate_receipt as validate_hmac_entry_receipt
        try:
            validate_hmac_entry_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(hmac_entry_receipt_path).read_text()))
            hmac_entry_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"HMAC entry equal receipt ignored: {error}", file=sys.stderr)

    hkdf_extract_all_profiles = False
    if hkdf_extract_receipt_path is not None:
        from hkdf_extract_equal import validate_receipt as validate_hkdf_extract_receipt
        try:
            validate_hkdf_extract_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(hkdf_extract_receipt_path).read_text()))
            hkdf_extract_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"HKDF extract equal receipt ignored: {error}", file=sys.stderr)
    hkdf_expand_all_profiles = False
    if hkdf_expand_receipt_path is not None:
        from hkdf_expand_equal import validate_receipt as validate_hkdf_expand_receipt
        try:
            validate_hkdf_expand_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(hkdf_expand_receipt_path).read_text()))
            hkdf_expand_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"HKDF expand equal receipt ignored: {error}", file=sys.stderr)
    aes128_sbox_all_profiles = False
    if aes128_sbox_receipt_path is not None:
        from aes128_sbox_equal import validate_receipt as validate_aes128_sbox_receipt
        try:
            validate_aes128_sbox_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(aes128_sbox_receipt_path).read_text()))
            aes128_sbox_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"AES S-box equal receipt ignored: {error}", file=sys.stderr)

    aes128_bitslice_all_profiles = False
    if aes128_bitslice_receipt_path is not None:
        from aes128_bitslice_equal import validate_receipt as validate_aes128_bitslice_receipt
        try:
            validate_aes128_bitslice_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(aes128_bitslice_receipt_path).read_text()))
            aes128_bitslice_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"AES bitslice equal receipt ignored: {error}", file=sys.stderr)
    aes128_mix_all_profiles = False
    if aes128_mix_receipt_path is not None:
        from aes128_mix_equal import validate_receipt as validate_aes128_mix_receipt
        try:
            validate_aes128_mix_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(aes128_mix_receipt_path).read_text()))
            aes128_mix_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"AES mix equal receipt ignored: {error}", file=sys.stderr)
    aes128_encrypt4_all_profiles = False
    if aes128_encrypt4_receipt_path is not None:
        from aes128_encrypt4_equal import validate_receipt as validate_aes128_encrypt4_receipt
        try:
            validate_aes128_encrypt4_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(aes128_encrypt4_receipt_path).read_text()))
            aes128_encrypt4_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"AES four-block encryption equal receipt ignored: {error}", file=sys.stderr)

    aes128_expand_all_profiles = False
    if aes128_expand_receipt_path is not None:
        from aes128_expand_equal import validate_receipt as validate_aes128_expand_receipt
        try:
            validate_aes128_expand_receipt(
                root, Path(build_dir).resolve(), json.loads(Path(aes128_expand_receipt_path).read_text()))
            aes128_expand_all_profiles = True
        except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
            print(f"AES key expansion equal receipt ignored: {error}", file=sys.stderr)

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
        tables = "\n\n".join(
            table(function, role, results_dir, graphs, roles,
                  equal_checked, x86_equal_checked, riscv64_equal_checked,
                  sha256_all_profiles=sha256_all_profiles, hmac_key_all_profiles=hmac_key_all_profiles, hmac_finish_all_profiles=hmac_finish_all_profiles, hmac_entry_all_profiles=hmac_entry_all_profiles, hkdf_extract_all_profiles=hkdf_extract_all_profiles, hkdf_expand_all_profiles=hkdf_expand_all_profiles, aes128_sbox_all_profiles=aes128_sbox_all_profiles, aes128_bitslice_all_profiles=aes128_bitslice_all_profiles, aes128_mix_all_profiles=aes128_mix_all_profiles, aes128_encrypt4_all_profiles=aes128_encrypt4_all_profiles, aes128_expand_all_profiles=aes128_expand_all_profiles, **claims)
            for function, role in functions
        )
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
    parser.add_argument("--chacha-block-equal-receipt")
    parser.add_argument("--poly1305-equal-receipt")
    parser.add_argument("--poly1305-init-equal-receipt")
    parser.add_argument("--poly1305-emit-equal-receipt")
    parser.add_argument("--poly1305-blocks-equal-receipt")
    parser.add_argument("--aead-decrypt-equal-receipt")
    parser.add_argument("--aead-encrypt-equal-receipt")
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
    parser.add_argument("--ed25519-scalar-mul-equal-receipt")
    parser.add_argument("--ed25519-scalar-reduce-equal-receipt")
    parser.add_argument("--ed25519-fe-pow-equal-receipt")
    parser.add_argument("--ed25519-point-encode-equal-receipt")
    parser.add_argument("--ed25519-point-double-equal-receipt")
    parser.add_argument("--ed25519-point-add-equal-receipt")
    parser.add_argument("--ed25519-point-mul-equal-receipt")
    parser.add_argument("--ed25519-point-decode-equal-receipt")
    parser.add_argument("--ed25519-public-key-equal-receipt")
    parser.add_argument("--ed25519-hash-equal-receipt")
    parser.add_argument("--ed25519-sign-equal-receipt")
    parser.add_argument("--ed25519-verify-equal-receipt")
    parser.add_argument("--ed25519-expand-equal-receipt")
    parser.add_argument("--sha256-equal-receipt")
    parser.add_argument("--hmac-key-equal-receipt")
    parser.add_argument("--hmac-finish-equal-receipt")
    parser.add_argument("--hmac-entry-equal-receipt")
    parser.add_argument("--hkdf-extract-equal-receipt")
    parser.add_argument("--hkdf-expand-equal-receipt")
    parser.add_argument("--aes128-sbox-equal-receipt")
    parser.add_argument("--aes128-bitslice-equal-receipt")
    parser.add_argument("--aes128-mix-equal-receipt")
    parser.add_argument("--aes128-encrypt4-equal-receipt")
    parser.add_argument("--aes128-expand-equal-receipt")
    parser.add_argument("--sha512-one-shot-equal-receipt")
    parser.add_argument("--sha512-blocks-equal-receipt")
    parser.add_argument("--sha512-final-equal-receipt")
    parser.add_argument("--sha512-update-equal-receipt")
    parser.add_argument("--ed25519-fe-mul-equal-receipt")
    parser.add_argument("--bls-fp-neg-equal-receipt")
    parser.add_argument("--bls-g1-neg-equal-receipt")
    parser.add_argument("--bls-g1-double-equal-receipt")
    parser.add_argument("--bls-g1-mul-equal-receipt")
    parser.add_argument("--bls-g1-in-subgroup-equal-receipt")
    parser.add_argument("--bls-g1-decode-equal-receipt")
    parser.add_argument("--kzg-validate-g1-equal-receipt")
    parser.add_argument("--bls-key-validate-point-equal-receipt")
    parser.add_argument("--bls-key-validate-equal-receipt")
    parser.add_argument("--bls-g1-uncompress-equal-receipt")
    parser.add_argument("--bls-g1-add-equal-receipt")
    parser.add_argument("--bls-g1-add-select-equal-receipt")
    parser.add_argument("--bls-g1-add-affine-equal-receipt")
    parser.add_argument("--bls-g2-add-equal-receipt")
    parser.add_argument("--bls-g2-double-equal-receipt")
    parser.add_argument("--bls-g2-neg-equal-receipt")
    parser.add_argument("--bls-fp-sub-equal-receipt")
    parser.add_argument("--bls-fp-add-equal-receipt")
    parser.add_argument("--bls-fp2-add-compat-equal-receipt")
    parser.add_argument("--bls-fp2-sub-compat-equal-receipt")
    parser.add_argument("--bls-fp2-mul-nr-compat-equal-receipt")
    parser.add_argument("--bls-fp2-neg-legacy-equal-receipt")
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
    parser.add_argument("--bls-fp-add-standard-equal-receipt")
    parser.add_argument("--bls-fp-mul-standard-equal-receipt")
    parser.add_argument("--bls-fp-sub-standard-equal-receipt")
    parser.add_argument("--bls-fp2-mul-equal-receipt")
    parser.add_argument("--bls-fp2-square-equal-receipt")
    parser.add_argument("--bls-fp2-mul-fp-equal-receipt")
    parser.add_argument("--bls-fp-canonical-equal-receipt")
    parser.add_argument("--bls-fp-pow-equal-receipt")
    parser.add_argument("--bls-fp-inverse-equal-receipt")
    parser.add_argument("--bls-fp2-inverse-equal-receipt")
    parser.add_argument("--bls-g1-affine-equal-receipt")
    parser.add_argument("--bls-g1-compress-equal-receipt")
    parser.add_argument("--bls-g2-compress-equal-receipt")
    parser.add_argument("--bls-g2-affine-equal-receipt")
    parser.add_argument("--bls-psi2-equal-receipt")
    parser.add_argument("--bls-psi-equal-receipt")
    parser.add_argument("--bls-fp6-inverse-equal-receipt")
    parser.add_argument("--bls-fp12-inverse-equal-receipt")
    parser.add_argument("--bls-fp2-sqrt-equal-receipt")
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
    parser.add_argument("--bls-final-exponentiation-equal-receipt")
    parser.add_argument("--bls-swu-g-equal-receipt")
    parser.add_argument("--bls-fp12-cyclotomic-pow-equal-receipt")
    parser.add_argument("--bls-fp12-frobenius-equal-receipt")
    parser.add_argument("--kzg-fr-canonical-equal-receipt")
    parser.add_argument("--kzg-fr-sub-equal-receipt")
    parser.add_argument("--kzg-fr-add-equal-receipt")
    parser.add_argument("--kzg-fr-mul-equal-receipt")
    parser.add_argument("--kzg-fr-from-digest-equal-receipt")
    parser.add_argument("--kzg-fr-inverse-equal-receipt")
    parser.add_argument("--kzg-shift-vals-equal-receipt")
    parser.add_argument("--kzg-roots-of-unity-equal-receipt")
    parser.add_argument("--kzg-fr-pow-equal-receipt")
    parser.add_argument("--kzg-fr-to-bytes-equal-receipt")
    parser.add_argument("--kzg-fr-from-bytes-equal-receipt")
    parser.add_argument("--bls-secret-key-equal-receipt")
    parser.add_argument("--kzg-blob-to-poly-equal-receipt")
    parser.add_argument("--kzg-challenge-equal-receipt")
    parser.add_argument("--kzg-cell-challenge-equal-receipt")
    parser.add_argument("--kzg-fr-from-u64-equal-receipt")
    parser.add_argument("--kzg-fr-neg-equal-receipt")
    parser.add_argument("--kzg-domain-equal-receipt")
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
        chacha_block_receipt_path=args.chacha_block_equal_receipt,
        poly1305_receipt_path=args.poly1305_equal_receipt,
        poly1305_init_receipt_path=args.poly1305_init_equal_receipt,
        poly1305_emit_receipt_path=args.poly1305_emit_equal_receipt,
        poly1305_blocks_receipt_path=args.poly1305_blocks_equal_receipt,
        aead_decrypt_receipt_path=args.aead_decrypt_equal_receipt,
        aead_encrypt_receipt_path=args.aead_encrypt_equal_receipt,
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
        x25519_invert_receipt_path=args.x25519_invert_equal_receipt,
        ed25519_fe_mul_receipt_path=args.ed25519_fe_mul_equal_receipt,
        bls_fp_neg_receipt_path=args.bls_fp_neg_equal_receipt,
        bls_g1_neg_receipt_path=args.bls_g1_neg_equal_receipt,
        bls_g1_double_receipt_path=args.bls_g1_double_equal_receipt,
        bls_g1_mul_receipt_path=args.bls_g1_mul_equal_receipt,
        bls_g1_in_subgroup_receipt_path=args.bls_g1_in_subgroup_equal_receipt,
        bls_g1_decode_receipt_path=args.bls_g1_decode_equal_receipt,
        kzg_validate_g1_receipt_path=args.kzg_validate_g1_equal_receipt,
        bls_key_validate_point_receipt_path=args.bls_key_validate_point_equal_receipt,
        bls_key_validate_receipt_path=args.bls_key_validate_equal_receipt,
        bls_g1_uncompress_receipt_path=args.bls_g1_uncompress_equal_receipt,
        bls_g1_add_receipt_path=args.bls_g1_add_equal_receipt,
        bls_g1_add_select_receipt_path=args.bls_g1_add_select_equal_receipt,
        bls_g1_add_affine_receipt_path=args.bls_g1_add_affine_equal_receipt,
        bls_g2_add_receipt_path=args.bls_g2_add_equal_receipt,
        bls_g2_double_receipt_path=args.bls_g2_double_equal_receipt,
        bls_fp_sqrt_receipt_path=args.bls_fp_sqrt_equal_receipt,
        bls_g2_neg_receipt_path=args.bls_g2_neg_equal_receipt,
        bls_fp_sub_receipt_path=args.bls_fp_sub_equal_receipt,
        kzg_fr_sub_receipt_path=args.kzg_fr_sub_equal_receipt,
        kzg_fr_add_receipt_path=args.kzg_fr_add_equal_receipt,
        kzg_fr_mul_receipt_path=args.kzg_fr_mul_equal_receipt,
        kzg_fr_from_digest_receipt_path=args.kzg_fr_from_digest_equal_receipt,
        kzg_fr_inverse_receipt_path=args.kzg_fr_inverse_equal_receipt,
        kzg_shift_vals_receipt_path=args.kzg_shift_vals_equal_receipt,
        kzg_roots_of_unity_receipt_path=args.kzg_roots_of_unity_equal_receipt,
        kzg_fr_pow_receipt_path=args.kzg_fr_pow_equal_receipt,
        kzg_fr_to_bytes_receipt_path=args.kzg_fr_to_bytes_equal_receipt,
        kzg_fr_from_bytes_receipt_path=args.kzg_fr_from_bytes_equal_receipt,
        bls_secret_key_receipt_path=args.bls_secret_key_equal_receipt,
        kzg_blob_to_poly_receipt_path=args.kzg_blob_to_poly_equal_receipt,
        kzg_challenge_receipt_path=args.kzg_challenge_equal_receipt,
        kzg_cell_challenge_receipt_path=args.kzg_cell_challenge_equal_receipt,
        kzg_fr_from_u64_receipt_path=args.kzg_fr_from_u64_equal_receipt,
        kzg_fr_neg_receipt_path=args.kzg_fr_neg_equal_receipt,
        kzg_domain_receipt_path=args.kzg_domain_equal_receipt,
        kzg_bit_reversal_receipt_path=args.kzg_bit_reversal_equal_receipt,
        aes_ghash_receipt_path=args.aes_ghash_equal_receipt,
        aes_gcm_ae_receipt_path=args.aes_gcm_ae_equal_receipt,
        aes_gcm_ad_receipt_path=args.aes_gcm_ad_equal_receipt,
        bls_fp_add_receipt_path=args.bls_fp_add_equal_receipt,
        bls_fp2_add_compat_receipt_path=args.bls_fp2_add_compat_equal_receipt,
        bls_fp2_sub_compat_receipt_path=args.bls_fp2_sub_compat_equal_receipt,
        bls_fp2_mul_nr_compat_receipt_path=args.bls_fp2_mul_nr_compat_equal_receipt,
        bls_fp2_neg_legacy_receipt_path=args.bls_fp2_neg_legacy_equal_receipt,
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
        bls_fp_add_standard_receipt_path=args.bls_fp_add_standard_equal_receipt,
        bls_fp_mul_standard_receipt_path=args.bls_fp_mul_standard_equal_receipt,
        bls_fp_sub_standard_receipt_path=args.bls_fp_sub_standard_equal_receipt,
        bls_fp2_mul_receipt_path=args.bls_fp2_mul_equal_receipt,
        bls_fp2_square_receipt_path=args.bls_fp2_square_equal_receipt,
        bls_fp2_mul_fp_receipt_path=args.bls_fp2_mul_fp_equal_receipt,
        bls_fp_canonical_receipt_path=args.bls_fp_canonical_equal_receipt,
        bls_fp_pow_receipt_path=args.bls_fp_pow_equal_receipt,
        bls_fp_inverse_receipt_path=args.bls_fp_inverse_equal_receipt,
        bls_fp2_inverse_receipt_path=args.bls_fp2_inverse_equal_receipt,
        bls_g1_affine_receipt_path=args.bls_g1_affine_equal_receipt,
        bls_g1_compress_receipt_path=args.bls_g1_compress_equal_receipt,
        bls_g2_compress_receipt_path=args.bls_g2_compress_equal_receipt,
        bls_g2_affine_receipt_path=args.bls_g2_affine_equal_receipt,
        bls_psi2_receipt_path=args.bls_psi2_equal_receipt,
        bls_psi_receipt_path=args.bls_psi_equal_receipt,
        bls_fp6_inverse_receipt_path=args.bls_fp6_inverse_equal_receipt,
        bls_fp12_inverse_receipt_path=args.bls_fp12_inverse_equal_receipt,
        bls_fp2_sqrt_receipt_path=args.bls_fp2_sqrt_equal_receipt,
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
        bls_final_exponentiation_receipt_path=args.bls_final_exponentiation_equal_receipt,
        bls_swu_g_receipt_path=args.bls_swu_g_equal_receipt,
        bls_fp12_cyclotomic_pow_receipt_path=args.bls_fp12_cyclotomic_pow_equal_receipt,
        bls_fp12_frobenius_receipt_path=args.bls_fp12_frobenius_equal_receipt,
        kzg_fr_canonical_receipt_path=args.kzg_fr_canonical_equal_receipt,
        x25519_receipt_path=args.x25519_equal_receipt,
        ed25519_scalar_mul_receipt_path=args.ed25519_scalar_mul_equal_receipt,
        ed25519_scalar_reduce_receipt_path=args.ed25519_scalar_reduce_equal_receipt,
        ed25519_fe_pow_receipt_path=args.ed25519_fe_pow_equal_receipt,
        ed25519_point_encode_receipt_path=args.ed25519_point_encode_equal_receipt,
        ed25519_point_double_receipt_path=args.ed25519_point_double_equal_receipt,
        ed25519_point_add_receipt_path=args.ed25519_point_add_equal_receipt,
        ed25519_point_mul_receipt_path=args.ed25519_point_mul_equal_receipt,
        ed25519_point_decode_receipt_path=args.ed25519_point_decode_equal_receipt,
        ed25519_public_key_receipt_path=args.ed25519_public_key_equal_receipt,
        ed25519_hash_receipt_path=args.ed25519_hash_equal_receipt,
        ed25519_sign_receipt_path=args.ed25519_sign_equal_receipt,
        ed25519_verify_receipt_path=args.ed25519_verify_equal_receipt,
        ed25519_expand_receipt_path=args.ed25519_expand_equal_receipt,
        sha256_receipt_path=args.sha256_equal_receipt,
        hmac_key_receipt_path=args.hmac_key_equal_receipt,
        hmac_finish_receipt_path=args.hmac_finish_equal_receipt,
        hmac_entry_receipt_path=args.hmac_entry_equal_receipt,
        hkdf_extract_receipt_path=args.hkdf_extract_equal_receipt,
        hkdf_expand_receipt_path=args.hkdf_expand_equal_receipt,
        aes128_sbox_receipt_path=args.aes128_sbox_equal_receipt,
        aes128_bitslice_receipt_path=args.aes128_bitslice_equal_receipt,
        aes128_mix_receipt_path=args.aes128_mix_equal_receipt,
        aes128_encrypt4_receipt_path=args.aes128_encrypt4_equal_receipt,
        aes128_expand_receipt_path=args.aes128_expand_equal_receipt,
        sha512_one_shot_receipt_path=args.sha512_one_shot_equal_receipt,
        sha512_blocks_receipt_path=args.sha512_blocks_equal_receipt,
        sha512_final_receipt_path=args.sha512_final_equal_receipt,
        sha512_update_receipt_path=args.sha512_update_equal_receipt,
    )


if __name__ == "__main__":
    cli()

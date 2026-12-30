#!/usr/bin/env python3
"""Prepare and check externally pinned native equal statements."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from threading import Lock
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_hmac_linked_images import check as check_artifacts
from prepare_riscv64_sail_profile import model_pin
from prepare_arm64_equal_review import source_digest as shared_digest, source_paths as shared_paths
import proof_replay_evidence as replay_evidence
from proof_replay_inputs import Ineligible

ROOT = Path(__file__).resolve().parents[2]
TARGETS = {
    "linux-arm64": ("ARM64", "AAPCS64"),
    "linux-x86_64": ("X86_64", "System V AMD64"),
    "linux-riscv64": ("RISCV64", "RV64GC LP64D"),
}
COMPACT_MANIFEST = b"ASM-EQUAL-COMPACT1\n"
COMPACT_MANIFEST_FIELDS = ("expected_statement", "source_closure_sha256")
COMPACT_DIGEST_MANIFEST = b"ASM-EQUAL-COMPACT2\n"
COMPACT_DIGEST_MANIFEST_FIELDS = ("expected_statement_sha256", "source_closure_sha256")
PROOF_CHECKS = {"supporting_checks": "passed", "kernel_replay": "fresh kernel; successful exit"}
BLS_G1_NEG_BRIDGE = frozenset((
    "Crypto.BlsG1Neg.ARM64Actual.Invocation.serialEthLib",
    "Crypto.BlsG1Neg.RISCV64Actual.Invocation.serialEthLib",
    "Crypto.BlsG1Neg.X86Profiles.Invocation.serialEthLib",
))


def bls_g1_neg_bridge_checks():
    return {"ethlib_bridge_axiom_audit": sorted(BLS_G1_NEG_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit"}


KZG_BIT_REVERSAL_BRIDGE = (
    "Crypto.KzgBitReversal.reference_eq_ethlib",
    "Crypto.KzgBitReversal.reversed_eq_ethlib",
)
KZG_BIT_REVERSAL_NATIVE = (
    "linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64",
)


def kzg_bit_reversal_bridge_checks():
    return {"ethlib_bridge_axiom_audit": list(KZG_BIT_REVERSAL_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit",
            "native_and_production_profiles": list(KZG_BIT_REVERSAL_NATIVE)}


KZG_DOMAIN_BRIDGE = (
    "Crypto.Kzg.Domain.Qualified.canonical_and_decoded",
    "Crypto.Kzg.Domain.Qualified.encoded_at",
)
KZG_DOMAIN_FPCR = "Crypto.Kzg.Domain.Qualified.ARM64.Scheduled.framed"
KZG_DOMAIN_VECTORS = "2b8bde3b16d8ee05b045e7f764dd3315208bd5dc96c2f4762de4e1ce428bcb1b"
KZG_DOMAIN_MUTATIONS = (
    *(f"PASS rejected {isa} linked {callee} target mutation"
      for isa in ("arm64", "x86_64", "riscv64") for callee in ("roots", "bit-reversal")),
    "PASS rejected riscv64 linked return fetch suffix mutation",
)
KZG_DOMAIN_NATIVE = (
    "linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64",
)


def kzg_domain_bridge_checks():
    return {"ethlib_bridge_axiom_audit": list(KZG_DOMAIN_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit",
            "fpcr_frame_kernel_replay": KZG_DOMAIN_FPCR,
            "native_and_production_profiles": list(KZG_DOMAIN_NATIVE),
            "montgomery_vector_sha256": KZG_DOMAIN_VECTORS,
            "linked_mutations": list(KZG_DOMAIN_MUTATIONS)}


P256_POINT_ADD_BRIDGE = frozenset((
    "Crypto.P256.PointAdd.reference_eq_ethlib_add",
    "Crypto.P256.PointAdd.zero_tuple_add_finite_counterexample",
))


P256_POINT_MUL_BRIDGE = frozenset((
    "Crypto.P256.PointMul.reference_eq_ethlib_mulBits",
    "Crypto.P256.PointMul.reference_eq_ethlib_mul",
))


P256_PUBLIC_KEY_BRIDGE = frozenset(("Crypto.P256.PublicKey.derive_eq_ethlib",))


def public_key_bridge_checks():
    return {"ethlib_bridge_axiom_audit": sorted(P256_PUBLIC_KEY_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit"}


def point_mul_bridge_checks():
    return {"ethlib_bridge_axiom_audit": sorted(P256_POINT_MUL_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit"}


def point_add_bridge_checks():
    return {"ethlib_bridge_axiom_audit": sorted(P256_POINT_ADD_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit"}


@dataclass(frozen=True)
class Proof:
    name: str
    namespace: str
    documentation: str
    functions: tuple
    check_artifacts: object
    targets: dict = field(default_factory=lambda: TARGETS)
    module: str = ""
    review_name: str = ""
    result_functions: tuple = ()

    @property
    def claims(self):
        return {
            target: {
                "profile": profile,
                "theorems": {function: f"Crypto.{self.namespace}.{isa}.{function.removeprefix('crypto_')}.equal"
                             for function in self.functions},
            }
            for target, (isa, profile) in self.targets.items()
        }

    @property
    def theorems(self):
        return {theorem for claim in self.claims.values() for theorem in claim["theorems"].values()}

    @property
    def receipt(self):
        return f"checked-equal-{self.name}.json"

    @property
    def support(self):
        return f"{self.name}-status.json"


HMAC = Proof("hmac-sha256", "HMACSHA256", "docs/reference/hmac.md",
             ("crypto_hmac_sha256", "crypto_hmac_key", "crypto_hmac_finish"), None)


def check_hkdf_artifacts(build, nm, root):
    from check_hkdf_linked_images import check
    return check(build, nm, root)


HKDF = Proof("hkdf-sha256", "HKDFSHA256", "docs/reference/hkdf.md",
             ("crypto_hkdf_extract", "crypto_hkdf_expand"), check_hkdf_artifacts)


def check_keccak_artifacts(build, nm, root):
    from check_keccak_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KECCAK.claims.keys():
        raise ValueError("Keccak-256 artifact evidence must cover all thirteen profiles")
    return artifacts


class KeccakProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        return {**claims, **{target + "-sha": claim for target, claim in claims.items()
                            if target != "linux-riscv64"}}


KECCAK = KeccakProof("keccak-256", "Keccak256", "docs/reference/keccak-256.md",
               ("crypto_keccak256",), check_keccak_artifacts, {
                   **TARGETS,
                   **{f"{os}-{isa}": TARGETS[f"linux-{isa}"]
                      for os in ("windows", "macos") for isa in ("arm64", "x86_64")},
               })


def check_chacha_artifacts(build, nm, root):
    from check_chacha20_xor_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != CHACHA.claims.keys():
        raise ValueError("ChaCha20 XOR requires all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


CHACHA = KeccakProof("chacha20-xor", "ChaCha20", "docs/reference/chacha20.md",
                    ("crypto_chacha20_xor",), check_chacha_artifacts, KECCAK.targets,
                    module="ChaCha20Xor", review_name="chacha20-xor",
                    result_functions=("crypto_chacha20_block", "crypto_chacha20_xor"))


def check_aead_encrypt_artifacts(build, nm, root):
    from check_chacha20_aead_encrypt_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != AEAD_ENCRYPT.claims.keys():
        raise ValueError("ChaCha20-Poly1305 encryption requires all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


AEAD_ENCRYPT = KeccakProof("chacha20-aead-encrypt", "AeadEncrypt", "docs/reference/chacha20-poly1305.md",
                          ("crypto_chacha20_aead_encrypt",), check_aead_encrypt_artifacts, KECCAK.targets,
                          module="ChaCha20AeadEncrypt", review_name="chacha20-aead-encrypt",
                          result_functions=("crypto_chacha20_aead_encrypt", "crypto_chacha20_aead_decrypt"))


def check_aead_decrypt_artifacts(build, nm, root):
    from check_chacha20_aead_decrypt_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != AEAD_DECRYPT.claims.keys():
        raise ValueError("ChaCha20-Poly1305 decryption requires all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


AEAD_DECRYPT = KeccakProof("chacha20-aead-decrypt", "AeadDecrypt", "docs/reference/chacha20-poly1305.md",
                          ("crypto_chacha20_aead_decrypt",), check_aead_decrypt_artifacts, KECCAK.targets,
                          module="ChaCha20AeadDecrypt", review_name="chacha20-aead-decrypt",
                          result_functions=("crypto_chacha20_aead_encrypt", "crypto_chacha20_aead_decrypt"))


def check_chacha_block_artifacts(build, nm, root):
    from check_chacha20_block_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != CHACHA_BLOCK.claims.keys():
        raise ValueError("ChaCha20 block requires all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


CHACHA_BLOCK = KeccakProof("chacha20-block", "ChaCha20", "docs/reference/chacha20.md",
                         ("crypto_chacha20_block",), check_chacha_block_artifacts, KECCAK.targets,
                         module="ChaCha20Block", review_name="chacha20-block",
                         result_functions=("crypto_chacha20_block", "crypto_chacha20_xor"))

def check_poly1305_artifacts(build, nm, root):
    from check_poly1305_mac_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != POLY1305.claims.keys():
        raise ValueError("Poly1305 MAC artifact evidence must cover all thirteen profiles")
    return json.loads(raw_json(artifacts))


POLY1305 = KeccakProof("poly1305", "Poly1305", "docs/reference/poly1305.md",
                 ("crypto_poly1305_mac",),
                 check_poly1305_artifacts, KECCAK.targets, module="Poly1305", review_name="poly1305-mac",
                 result_functions=("crypto_poly1305_mac", "crypto_poly1305_init",
                                   "crypto_poly1305_blocks", "crypto_poly1305_emit"))


def check_poly1305_init_artifacts(build, nm, root):
    from check_poly1305_init_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != POLY1305_INIT.claims.keys():
        raise ValueError("Poly1305 initializer artifact evidence must cover all thirteen profiles")
    return json.loads(raw_json(artifacts))


POLY1305_INIT = KeccakProof(
    "poly1305-init", "Poly1305", "docs/reference/poly1305.md",
    ("crypto_poly1305_init",), check_poly1305_init_artifacts, KECCAK.targets,
    module="Poly1305Init", review_name="poly1305-init", result_functions=POLY1305.result_functions,
)

def check_poly1305_emit_artifacts(build, nm, root):
    from check_poly1305_emit_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != POLY1305_EMIT.claims.keys():
        raise ValueError("Poly1305 emitter artifact evidence must cover all thirteen profiles")
    return json.loads(raw_json(artifacts))


POLY1305_EMIT = KeccakProof(
    "poly1305-emit", "Poly1305", "docs/reference/poly1305.md",
    ("crypto_poly1305_emit",), check_poly1305_emit_artifacts, KECCAK.targets,
    module="Poly1305Emit", review_name="poly1305-emit", result_functions=POLY1305.result_functions,
)

def check_poly1305_blocks_artifacts(build, nm, root):
    from check_poly1305_blocks_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != POLY1305_BLOCKS.claims.keys():
        raise ValueError("Poly1305 blocks routine artifact evidence must cover all thirteen profiles")
    return json.loads(raw_json(artifacts))


POLY1305_BLOCKS = KeccakProof(
    "poly1305-blocks", "Poly1305", "docs/reference/poly1305.md",
    ("crypto_poly1305_blocks",), check_poly1305_blocks_artifacts, KECCAK.targets,
    module="Poly1305Blocks", review_name="poly1305-blocks", result_functions=POLY1305.result_functions,
)

CHACHA20_POLY1305 = Proof(
    "chacha20-poly1305", "Poly1305", "docs/reference/chacha20-poly1305.md",
    ("crypto_chacha20_aead_encrypt", "crypto_chacha20_aead_decrypt"),
    check_poly1305_artifacts, KECCAK.targets, module="ChaCha20Poly1305", review_name="chacha20-poly1305",
)


def check_ctr_artifacts(build, nm, root):
    from check_aes128_ctr_linked_images import check
    return check(build, nm, root)


CTR = Proof("aes128-ctr", "AES128CTR", "docs/reference/ctr.md",
            ("crypto_aes128_ctr", "crypto_aes128_ctr_xor"), check_ctr_artifacts, KECCAK.targets,
            review_name="aes128-ctr")

AES_CORE = Proof(
    "aes128-core", "AES128CTR", "docs/reference/aes.md",
    ("crypto_aes128_expand", "crypto_aes128_encrypt4", "crypto_aes128_bitslice", "crypto_aes128_sbox", "crypto_aes128_mix"),
    check_ctr_artifacts, KECCAK.targets, module="AES128Core", review_name="aes128-core",
)


def check_aes_ghash_artifacts(build, nm, root):
    from check_aes128_ghash_linked_images import check
    return check(build, nm, root)


AES_GHASH = Proof(
    "aes128-ghash", "AES128CTR", "docs/reference/gcm.md", ("crypto_aes128_ghash",),
    check_aes_ghash_artifacts, KECCAK.targets, module="AES128GHASHEqual", review_name="aes128-ghash",
    result_functions=("crypto_aes128_gcm_ae", "crypto_aes128_gcm_ad", "crypto_aes128_ghash"),
)


def check_aes_gcm_ae_artifacts(build, nm, root):
    from check_aes128_gcm_ae_linked_images import check
    return check(build, nm, root)


AES_GCM_AE = Proof(
    "aes128-gcm-ae", "AES128GCMAE", "docs/reference/gcm.md", ("crypto_aes128_gcm_ae",),
    check_aes_gcm_ae_artifacts, KECCAK.targets, module="AES128GCMAEEqual", review_name="aes128-gcm-ae",
    result_functions=AES_GHASH.result_functions,
)


def check_aes_gcm_ad_artifacts(build, nm, root):
    from check_aes128_gcm_ae_linked_images import OPEN, check
    return check(build, nm, root, wrapper=OPEN)


AES_GCM_AD = Proof(
    "aes128-gcm-ad", "AES128GCMAD", "docs/reference/gcm.md", ("crypto_aes128_gcm_ad",),
    check_aes_gcm_ad_artifacts, KECCAK.targets, module="AES128GCMADEqual", review_name="aes128-gcm-ad",
    result_functions=AES_GHASH.result_functions,
)


def check_sha512_init_artifacts(build, nm, root):
    from check_sha512_init_linked_images import check
    return check(build, nm, root)


SHA512_INIT = KeccakProof(
    "sha512-init", "SHA512", "docs/reference/sha-512.md", ("crypto_sha512_init",),
    check_sha512_init_artifacts, KECCAK.targets, module="SHA512Init", review_name="sha512-init",
    result_functions=("crypto_sha512", "crypto_sha512_init", "crypto_sha512_update", "crypto_sha512_final",
                      "crypto_sha512_blocks"),
)


def check_x25519_cswap_artifacts(build, nm, root):
    from check_x25519_cswap_linked_images import check
    return check(build, nm, root)


X25519_CSWAP = KeccakProof(
    "x25519-cswap", "X25519Cswap", "docs/reference/x25519.md", ("crypto_x25519_cswap",),
    check_x25519_cswap_artifacts, KECCAK.targets, module="X25519Cswap", review_name="x25519-cswap",
    result_functions=("crypto_x25519", "crypto_x25519_invert", "crypto_x25519_mul", "crypto_x25519_mul_a24",
                      "crypto_x25519_add", "crypto_x25519_sub", "crypto_x25519_cswap"),
)


def check_kzg_cell_indices_artifacts(build, nm, root):
    from check_kzg_cell_indices_linked_images import check
    artifacts = check(build, nm, root)
    if set(artifacts) != set(KZG_CELL_INDICES.claims):
        raise ValueError("KZG cell-index proof requires seven baseline and six accelerated images")
    return artifacts


def check_x25519_add_artifacts(build, nm, root):
    from check_x25519_add_linked_images import check_standard
    return check_standard(build, nm, root)


X25519_ADD = KeccakProof(
    "x25519-add", "X25519.Add.Standard", "docs/reference/x25519.md", ("crypto_x25519_add",),
    check_x25519_add_artifacts, KECCAK.targets, module="X25519AddStandardEqual", review_name="x25519-add",
    result_functions=("crypto_x25519", "crypto_x25519_invert", "crypto_x25519_mul",
                      "crypto_x25519_mul_a24", "crypto_x25519_add", "crypto_x25519_sub",
                      "crypto_x25519_cswap"),
)


def check_ed25519_fe_add_artifacts(build, nm, root):
    from check_ed25519_fe_add_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(artifacts) != expected:
        raise ValueError("Ed25519 field addition requires seven baseline and six accelerated images")
    return artifacts


class Ed25519AddProof(Proof):
    @property
    def claims(self):
        claims = {}
        for target, (isa, profile) in self.targets.items():
            theorem = {"crypto_ed25519_fe_add": f"Crypto.Ed25519.Add.{isa}.Standard.ed25519_fe_add.equal"}
            claims[target] = {"profile": profile, "theorems": theorem}
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": theorem}
        return claims


ED25519_FE_ADD = Ed25519AddProof(
    "ed25519-fe-add", "Ed25519.Add", "docs/reference/ed25519.md", ("crypto_ed25519_fe_add",),
    check_ed25519_fe_add_artifacts, KECCAK.targets, module="Ed25519FeAddEqual", review_name="ed25519-fe-add",
    result_functions=(
        "crypto_ed25519_public_key",
        "crypto_ed25519_sign",
        "crypto_ed25519_verify",
        "crypto_ed25519_expand",
        "crypto_ed25519_hash",
        "crypto_ed25519_scalar_reduce",
        "crypto_ed25519_scalar_mul",
        "crypto_ed25519_scalar_add",
        "crypto_ed25519_point_mul",
        "crypto_ed25519_point_add",
        "crypto_ed25519_point_double",
        "crypto_ed25519_point_encode",
        "crypto_ed25519_point_decode",
        "crypto_ed25519_fe_pow",
        "crypto_ed25519_fe_mul",
        "crypto_ed25519_fe_add",
        "crypto_ed25519_fe_sub",
        "crypto_ed25519_fe_freeze",
    ),
)


def check_x25519_sub_artifacts(build, nm, root):
    from check_x25519_sub_linked_images import check
    return check(build, nm, root)


X25519_SUB = KeccakProof(
    "x25519-sub", "X25519.Sub.Standard", "docs/reference/x25519.md", ("crypto_x25519_sub",),
    check_x25519_sub_artifacts, KECCAK.targets, module="X25519SubStandardEqual", review_name="x25519-sub",
    result_functions=X25519_ADD.result_functions,
)


def check_ed25519_fe_sub_artifacts(build, nm, root):
    from check_ed25519_fe_sub_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(artifacts) != expected:
        raise ValueError("Ed25519 field subtraction requires seven baseline and six accelerated images")
    return artifacts


class Ed25519SubProof(Proof):
    @property
    def claims(self):
        claims = {}
        for target, (isa, profile) in self.targets.items():
            theorem = {"crypto_ed25519_fe_sub": f"Crypto.Ed25519.Sub.{isa}.Standard.ed25519_fe_sub.equal"}
            claims[target] = {"profile": profile, "theorems": theorem}
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": theorem}
        return claims


ED25519_FE_SUB = Ed25519SubProof(
    "ed25519-fe-sub", "Ed25519.Sub", "docs/reference/ed25519.md", ("crypto_ed25519_fe_sub",),
    check_ed25519_fe_sub_artifacts, KECCAK.targets, module="Ed25519SubEqual", review_name="ed25519-fe-sub",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_fe_freeze_artifacts(build, nm, root):
    from check_ed25519_fe_freeze_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(artifacts) != expected:
        raise ValueError("Ed25519 field freeze requires seven baseline and six accelerated images")
    return artifacts


class Ed25519FreezeProof(Proof):
    @property
    def claims(self):
        claims = {}
        for target, (isa, profile) in self.targets.items():
            theorem = {"crypto_ed25519_fe_freeze": f"Crypto.Ed25519.Freeze.{isa}.Standard.ed25519_fe_freeze.equal"}
            claims[target] = {"profile": profile, "theorems": theorem}
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": theorem}
        return claims


ED25519_FE_FREEZE = Ed25519FreezeProof(
    "ed25519-fe-freeze", "Ed25519.Freeze", "docs/reference/ed25519.md",
    ("crypto_ed25519_fe_freeze",), check_ed25519_fe_freeze_artifacts, KECCAK.targets,
    module="Ed25519FreezeEqual", review_name="ed25519-fe-freeze",
    result_functions=ED25519_FE_ADD.result_functions,
)



def check_modular_add_artifacts(build, nm, root, kind):
    from check_modular_add_linked_images import check
    return check(build, nm, root, kind=kind)


class SecpModularProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated",
                                           "theorems": claims[target]["theorems"].copy()}
        return claims


class P256FieldProof(SecpModularProof):
    """Distinguish the status-returning ABI from the original result-first internal model."""

    @property
    def claims(self):
        claims = super().claims
        for row in claims.values():
            row["theorems"] = {fn: name.replace(".p256_mod_", ".Standard.p256_mod_")
                               for fn, name in row["theorems"].items()}
        return claims


P256_MOD_ADD = P256FieldProof(
    "p256-mod-add", "P256.ModAdd", "docs/reference/p256.md", ("crypto_p256_mod_add",),
    lambda build, nm, root: check_modular_add_artifacts(build, nm, root, "p256"),
    KECCAK.targets, module="ModularAdd", review_name="p256-mod-add",
    result_functions=(
        "crypto_p256_public_key",
        "crypto_p256_ecdh",
        "crypto_p256_sign",
        "crypto_p256_verify",
        "crypto_p256_point_load",
        "crypto_p256_point_mul",
        "crypto_p256_point_add",
        "crypto_p256_point_double",
        "crypto_p256_point_affine",
        "crypto_p256_mod_pow",
        "crypto_p256_mod_mul",
        "crypto_p256_mod_add",
        "crypto_p256_mod_sub",
    ),
)


SECP256K1_MOD_ADD = SecpModularProof(
    "secp256k1-mod-add", "Secp256k1.ModAdd", "docs/reference/secp256k1.md", ("crypto_secp256k1_mod_add",),
    lambda build, nm, root: check_modular_add_artifacts(build, nm, root, "secp256k1"),
    KECCAK.targets, module="ModularAdd", review_name="secp256k1-mod-add",
    result_functions=(
        "crypto_secp256k1_public_key",
        "crypto_secp256k1_decompress",
        "crypto_secp256k1_ecdh",
        "crypto_secp256k1_sign",
        "crypto_secp256k1_verify",
        "crypto_secp256k1_lift_x",
        "crypto_secp256k1_point_mul",
        "crypto_secp256k1_point_add",
        "crypto_secp256k1_point_double",
        "crypto_secp256k1_point_affine",
        "crypto_secp256k1_mod_pow",
        "crypto_secp256k1_mod_mul",
        "crypto_secp256k1_mod_add",
        "crypto_secp256k1_mod_sub",
    ),
)


def check_ed25519_scalar_add_artifacts(build, nm, root):
    from check_ed25519_scalar_add_callers import check as check_callers
    leaves = check_modular_add_artifacts(build, nm, root, "ed25519")
    callers = check_callers(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(leaves) != expected or set(callers) != expected:
        raise ValueError("Ed25519 scalar addition requires seven baseline and six accelerated images")
    return {target: {"leaf": leaves[target], "callers": callers[target]} for target in sorted(expected)}


class Ed25519ScalarAddProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems":
                    {"crypto_ed25519_scalar_add": f"Crypto.Ed25519.ScalarAdd.{isa}.ed25519_scalar_add.equal"}}
        return claims


ED25519_SCALAR_ADD = Ed25519ScalarAddProof(
    "ed25519-scalar-add", "Ed25519.ScalarAdd", "docs/reference/ed25519.md", ("crypto_ed25519_scalar_add",),
    check_ed25519_scalar_add_artifacts,
    KECCAK.targets, module="ModularAdd", review_name="ed25519-scalar-add",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_modular_sub_artifacts(build, nm, root, kind):
    from check_modular_sub_linked_images import check
    return check(build, nm, root, kind=kind)


P256_MOD_SUB = P256FieldProof(
    "p256-mod-sub", "P256.ModSub", "docs/reference/p256.md", ("crypto_p256_mod_sub",),
    lambda build, nm, root: check_modular_sub_artifacts(build, nm, root, "p256"),
    KECCAK.targets, module="ModularSub", review_name="p256-mod-sub",
    result_functions=P256_MOD_ADD.result_functions,
)


SECP256K1_MOD_SUB = SecpModularProof(
    "secp256k1-mod-sub", "Secp256k1.ModSub", "docs/reference/secp256k1.md", ("crypto_secp256k1_mod_sub",),
    lambda build, nm, root: check_modular_sub_artifacts(build, nm, root, "secp256k1"),
    KECCAK.targets, module="ModularSub", review_name="secp256k1-mod-sub",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)


MODULAR_PROOFS = {
    proof.name: proof for proof in
    (P256_MOD_ADD, SECP256K1_MOD_ADD, ED25519_SCALAR_ADD, P256_MOD_SUB, SECP256K1_MOD_SUB)
}


def check_x25519_mul_a24_artifacts(build, nm, root):
    from check_x25519_mul_a24_linked_images import check
    return check(build, nm, root)


X25519_MUL_A24 = KeccakProof(
    "x25519-mul-a24", "X25519.MulA24", "docs/reference/x25519.md", ("crypto_x25519_mul_a24",),
    check_x25519_mul_a24_artifacts, KECCAK.targets, module="X25519MulA24", review_name="x25519-mul-a24",
    result_functions=X25519_ADD.result_functions,
)


def check_x25519_mul_artifacts(build, nm, root):
    from check_x25519_mul_linked_images import check
    return check(build, nm, root)


X25519_MUL = KeccakProof(
    "x25519-mul", "X25519.Mul.Standard", "docs/reference/x25519.md", ("crypto_x25519_mul",),
    check_x25519_mul_artifacts, KECCAK.targets, module="X25519MulStandard", review_name="x25519-mul",
    result_functions=X25519_ADD.result_functions,
)




def check_x25519_invert_artifacts(build, nm, root):
    from check_x25519_invert_linked_images import check
    return check(build, nm, root)


X25519_INVERT = KeccakProof(
    "x25519-invert", "X25519.Invert", "docs/reference/x25519.md", ("crypto_x25519_invert",),
    check_x25519_invert_artifacts, KECCAK.targets, module="X25519Invert", review_name="x25519-invert",
    result_functions=X25519_ADD.result_functions,
)




def check_x25519_artifacts(build, nm, root):
    from check_x25519_linked_images import check
    artifacts = check(build, nm, root=root)
    if artifacts.keys() != X25519.claims.keys():
        raise ValueError("x25519 linked artifact profiles differ from the registered claims")
    return artifacts


X25519 = KeccakProof(
    "x25519", "X25519.Ladder", "docs/reference/x25519.md", ("crypto_x25519",),
    check_x25519_artifacts, KECCAK.targets, module="X25519.AllEqual", review_name="x25519",
    result_functions=X25519_ADD.result_functions,
)


class Ed25519PublicKeyProof(Proof):
    @property
    def claims(self):
        base = {
            target: {"profile": abi,
                     "theorems": {function: f"Crypto.{self.namespace}.{isa}.Qualified.{function}.equal"
                                  for function in self.functions}}
            for target, (isa, abi) in self.targets.items()
        }
        return base | {target + "-sha": claim for target, claim in base.items() if target != "linux-riscv64"}


def check_ed25519_public_key_artifacts(build, nm, root):
    from check_ed25519_public_key_entry_image import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_PUBLIC_KEY.claims):
        raise ValueError("Ed25519 PublicKey requires all thirteen linked profiles")
    return json.loads(raw_json(images))


ED25519_PUBLIC_KEY = Ed25519PublicKeyProof(
    "ed25519-public-key", "Ed25519.PublicKey", "docs/reference/ed25519.md",
    ("crypto_ed25519_public_key",), check_ed25519_public_key_artifacts, KECCAK.targets,
    module="Ed25519PublicKey.AllEqual", review_name="ed25519-public-key",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_sha512_blocks_artifacts(build, nm, root):
    from check_sha512_blocks_linked_images import check
    return check(build, root=root, nm=nm)


SHA512_BLOCKS = KeccakProof(
    "sha512-blocks", "SHA512Blocks", "docs/reference/sha-512.md",
    ("crypto_sha512_blocks",), check_sha512_blocks_artifacts, KECCAK.targets,
    module="SHA512Blocks.AllEqual", review_name="sha512-blocks",
    result_functions=SHA512_INIT.result_functions,
)


def check_sha512_final_artifacts(build, nm, root):
    from check_sha512_final_linked_images import check
    return check(build, root=root, nm=nm)


SHA512_FINAL = KeccakProof(
    "sha512-final", "SHA512Final", "docs/reference/sha-512.md",
    ("crypto_sha512_final",), check_sha512_final_artifacts, KECCAK.targets,
    module="SHA512Final.AllEqual", review_name="sha512-final",
    result_functions=SHA512_INIT.result_functions,
)


def check_sha512_update_artifacts(build, nm, root):
    from check_sha512_update_linked_images import check
    return check(build, root=root, nm=nm)


SHA512_UPDATE = KeccakProof(
    "sha512-update", "SHA512Update", "docs/reference/sha-512.md",
    ("crypto_sha512_update",), check_sha512_update_artifacts, KECCAK.targets,
    module="SHA512Update.AllEqual", review_name="sha512-update",
    result_functions=SHA512_INIT.result_functions,
)


def check_sha512_one_shot_artifacts(build, nm, root):
    from check_sha512_one_shot_linked_images import check
    return check(build, nm, root)


SHA512_ONE_SHOT = KeccakProof(
    "sha512-one-shot", "SHA512OneShot", "docs/reference/sha-512.md",
    ("crypto_sha512",), check_sha512_one_shot_artifacts, KECCAK.targets,
    module="SHA512OneShot.AllEqual", review_name="sha512-one-shot",
    result_functions=SHA512_INIT.result_functions,
)


def check_ed25519_expand_artifacts(build, nm, root):
    from check_ed25519_expand_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.claims)
    if set(artifacts) != expected:
        raise ValueError("Ed25519 Expand requires seven baseline and six accelerated images")
    return json.loads(json.dumps(artifacts))


ED25519_EXPAND = KeccakProof(
    "ed25519-expand", "Ed25519.Expand", "docs/reference/ed25519.md",
    ("crypto_ed25519_expand",), check_ed25519_expand_artifacts, KECCAK.targets,
    module="Ed25519Expand.AllEqual", review_name="ed25519-expand",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_hash_artifacts(build, nm, root):
    from check_ed25519_hash_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_HASH.claims):
        raise ValueError("Ed25519 hash requires all thirteen linked profiles")
    return json.loads(raw_json(images))


ED25519_HASH = KeccakProof(
    "ed25519-hash", "Ed25519.Hash", "docs/reference/ed25519.md",
    ("crypto_ed25519_hash",), check_ed25519_hash_artifacts, KECCAK.targets,
    module="Ed25519Hash.AllEqual", review_name="ed25519-hash",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_sign_artifacts(build, nm, root):
    from check_ed25519_sign_entry_image import check
    models = {}
    for key, isa in (("arm64", "ARM64"), ("x86", "X86"), ("riscv64", "RISCV64")):
        path = ROOT / f"tests/runner/lean/Ed25519Sign{isa}Linked.json"
        models[f"{key}_linked"] = json.loads(path.read_bytes())
    profiles = check(build, nm, root, **models)
    if profiles.keys() != ED25519_SIGN.claims.keys():
        raise ValueError("Ed25519 signing requires all thirteen linked profiles")
    for profile, record in profiles.items():
        qualified = record["artifacts"]["relink" if profile.startswith("macos-") else "runner"]
        isa = "arm64" if "arm64" in profile else "x86_64" if "x86_64" in profile else "riscv64"
        expected = {"arm64": 40, "x86_64": 32, "riscv64": 32}[isa]
        if len(qualified.get(f"{isa}_child_closure", [])) != expected:
            raise ValueError(f"{profile}: incomplete transitive Ed25519 signing link")
    return json.loads(raw_json(profiles))


ED25519_SIGN = KeccakProof(
    "ed25519-sign", "Ed25519.Sign", "docs/reference/ed25519.md",
    ("crypto_ed25519_sign",), check_ed25519_sign_artifacts, KECCAK.targets,
    module="Ed25519Sign", review_name="ed25519-sign",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_verify_artifacts(build, nm, root):
    from check_ed25519_verify_entry_image import check
    profiles = check(build, nm, root)
    if profiles.keys() != ED25519_VERIFY.claims.keys():
        raise ValueError("Ed25519 verification requires all thirteen linked profiles")
    for profile, record in profiles.items():
        link = record["artifacts"]["relink" if profile.startswith("macos-") else "runner"]
        width = 37 if "arm64" in profile else 29
        if len(link["child_closure"]) != width or len(link["decoder"]["offsets"]) != 8:
            raise ValueError(f"{profile}: incomplete verifier linked closure")
    return json.loads(raw_json(profiles))


ED25519_VERIFY = KeccakProof(
    "ed25519-verify", "Ed25519.Verify", "docs/reference/ed25519.md",
    ("crypto_ed25519_verify",), check_ed25519_verify_artifacts, KECCAK.targets,
    module="Ed25519Verify", review_name="ed25519-verify",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_scalar_mul_artifacts(build, nm, root):
    from check_ed25519_scalar_mul_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(artifacts) != expected:
        raise ValueError("Ed25519 scalar multiplication requires seven baseline and six accelerated images")
    return artifacts


class Ed25519ScalarMulProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems":
                    {"crypto_ed25519_scalar_mul": f"Crypto.Ed25519.ScalarMul.{isa}.ed25519_scalar_mul.equal"}}
        return claims


ED25519_SCALAR_MUL = Ed25519ScalarMulProof(
    "ed25519-scalar-mul", "Ed25519.ScalarMul", "docs/reference/ed25519.md",
    ("crypto_ed25519_scalar_mul",), check_ed25519_scalar_mul_artifacts, KECCAK.targets,
    module="Ed25519ScalarMulEqual", review_name="ed25519-scalar-mul",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_scalar_reduce_artifacts(build, nm, root):
    from check_ed25519_scalar_reduce_linked_images import check
    artifacts = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(artifacts) != expected:
        raise ValueError("Ed25519 scalar reduction requires seven baseline and six accelerated images")
    return artifacts


class Ed25519ScalarReduceProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems":
                    {"crypto_ed25519_scalar_reduce": f"Crypto.Ed25519.ScalarReduce.{isa}.ed25519_scalar_reduce.equal"}}
        return claims


ED25519_SCALAR_REDUCE = Ed25519ScalarReduceProof(
    "ed25519-scalar-reduce", "Ed25519.ScalarReduce", "docs/reference/ed25519.md",
    ("crypto_ed25519_scalar_reduce",), check_ed25519_scalar_reduce_artifacts, KECCAK.targets,
    module="Ed25519ScalarReduceEqual", review_name="ed25519-scalar-reduce",
    result_functions=ED25519_FE_ADD.result_functions,
)


ED25519_FE_POW_TARGETS = {
    **KECCAK.targets,
    **{target + "-sha": (isa, profile + " accelerated")
       for target, (isa, profile) in KECCAK.targets.items() if target != "linux-riscv64"},
}


def check_ed25519_fe_pow_artifacts(build, nm, root):
    from check_ed25519_fe_pow_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 field exponentiation requires seven baseline and six accelerated images")
    return images


ED25519_FE_POW = Proof(
    "ed25519-fe-pow", "Ed25519.FePow", "docs/reference/ed25519.md",
    ("crypto_ed25519_fe_pow",), check_ed25519_fe_pow_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519FePow.AllEqual", review_name="ed25519-fe-pow",
    result_functions=ED25519_FE_ADD.result_functions,
)


class Ed25519PointProof(Proof):
    @property
    def claims(self):
        function, = self.functions
        return {
            target: {"profile": profile,
                     "theorems": {function: f"Crypto.{self.namespace}.{isa}.{function}.equal"}}
            for target, (isa, profile) in self.targets.items()
        }


def check_ed25519_point_encode_artifacts(build, nm, root):
    from check_ed25519_point_encode_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 point encoding requires seven baseline and six accelerated images")
    return images


ED25519_POINT_ENCODE = Ed25519PointProof(
    "ed25519-point-encode", "Ed25519.PointEncode", "docs/reference/ed25519.md",
    ("crypto_ed25519_point_encode",), check_ed25519_point_encode_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519PointEncode.AllEqual", review_name="ed25519-point-encode",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_point_double_artifacts(build, nm, root):
    from check_ed25519_point_double_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 point doubling requires seven baseline and six accelerated images")
    return images


ED25519_POINT_DOUBLE = Ed25519PointProof(
    "ed25519-point-double", "Ed25519.PointDouble", "docs/reference/ed25519.md",
    ("crypto_ed25519_point_double",), check_ed25519_point_double_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519PointDouble.AllEqual", review_name="ed25519-point-double",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_point_add_artifacts(build, nm, root):
    from check_ed25519_point_add_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 point addition requires seven baseline and six accelerated images")
    return images


ED25519_POINT_ADD = Ed25519PointProof(
    "ed25519-point-add", "Ed25519.PointAdd", "docs/reference/ed25519.md",
    ("crypto_ed25519_point_add",), check_ed25519_point_add_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519PointAdd.AllEqual", review_name="ed25519-point-add",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_point_mul_artifacts(build, nm, root):
    from check_ed25519_point_mul_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 point multiplication requires seven baseline and six accelerated images")
    return images


ED25519_POINT_MUL = Ed25519PointProof(
    "ed25519-point-mul", "Ed25519.PointMul", "docs/reference/ed25519.md",
    ("crypto_ed25519_point_mul",), check_ed25519_point_mul_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519PointMul.AllEqual", review_name="ed25519-point-mul",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_point_decode_artifacts(build, nm, root):
    from check_ed25519_point_decode_linked_images import check
    images = check(build, nm, root)
    if set(images) != set(ED25519_FE_POW_TARGETS):
        raise ValueError("Ed25519 point decoding requires seven baseline and six accelerated images")
    return images


ED25519_POINT_DECODE = Ed25519PointProof(
    "ed25519-point-decode", "Ed25519.PointDecode", "docs/reference/ed25519.md",
    ("crypto_ed25519_point_decode",), check_ed25519_point_decode_artifacts, ED25519_FE_POW_TARGETS,
    module="Ed25519PointDecode.AllEqual", review_name="ed25519-point-decode",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_ed25519_fe_mul_artifacts(build, nm, root):
    from check_ed25519_fe_mul_linked_images import check
    images = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(images) != expected:
        raise ValueError("Ed25519 field multiplication requires seven baseline and six accelerated images")
    return images


ED25519_FE_MUL = Proof(
    "ed25519-fe-mul", "Ed25519.FeMul", "docs/reference/ed25519.md", ("crypto_ed25519_fe_mul",),
    check_ed25519_fe_mul_artifacts, {**KECCAK.targets, **{target + "-sha": spec for target, spec in KECCAK.targets.items() if target != "linux-riscv64"}}, module="Ed25519FeMul", review_name="ed25519-fe-mul",
    result_functions=ED25519_FE_ADD.result_functions,
)


def check_bls_fp_neg_artifacts(build, nm, root):
    from check_bls_fp_neg_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    expected_baseline = {f"{os_name}-{isa}" for os_name in ("linux", "windows", "macos")
                         for isa in ("arm64", "x86_64")} | {"linux-riscv64"}
    expected_accelerated = expected_baseline - {"linux-riscv64"}
    if set(baseline) != expected_baseline or set(accelerated) != expected_accelerated:
        raise ValueError("BLS Fp negation requires seven baseline and six accelerated images")
    return {**baseline, "accelerated": accelerated}



class BlsFpNegProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.Standard.Actual.Ambient",
                  "X86_64": "X86_64.Standard.ActualRules.Ambient",
                  "RISCV64": "RISCV64.Standard.Actual.Ambient"}
        return {target: {"profile": profile,
                         "theorems": {"crypto_bls_fp_neg":
                             f"Crypto.BlsFpNeg.{suffix[isa]}.bls_fp_neg.equal"}}
                for target, (isa, profile) in self.targets.items()}


BLS_FP_NEG = BlsFpNegProof(
    "bls-fp-neg", "BlsFpNeg", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_neg",), check_bls_fp_neg_artifacts, KECCAK.targets,
    module="BlsFpNegEqual", review_name="bls-fp-neg",
    result_functions=(
        "crypto_bls_g1_decode",
        "crypto_bls_g1_compress",
        "crypto_bls_g1_add",
        "crypto_bls_g1_add_select",
        "crypto_bls_g1_neg",
        "crypto_bls_g2_decode",
        "crypto_bls_g2_compress",
        "crypto_bls_fp_mul",
        "crypto_bls_fp_mul_standard",
        "crypto_bls_fp_add",
        "crypto_bls_fp_add_standard",
        "crypto_bls_fp_sub",
        "crypto_bls_fp_sub_standard",
        "crypto_bls_fp_neg",
        "crypto_bls_fp_pow",
        "crypto_bls_fp_inverse",
        "crypto_bls_fp_sqrt",
        "crypto_bls_fp_from_bytes",
        "crypto_bls_fp_canonical",
        "crypto_bls_fp_to_bytes",
        "crypto_bls_fp_sign_bit",
        "crypto_bls_g1_double",
        "crypto_bls_g1_add_affine",
        "crypto_bls_g1_mul",
        "crypto_bls_g1_affine",
        "crypto_bls_g1_in_subgroup",
        "crypto_bls_g1_uncompress",
        "crypto_bls_fp2_add",
        "crypto_bls_fp2_add_compat",
        "crypto_bls_fp2_sub",
        "crypto_bls_fp2_sub_compat",
        "crypto_bls_fp2_neg",
        "crypto_bls_fp2_neg_legacy",
        "crypto_bls_fp2_mul",
        "crypto_bls_fp2_square",
        "crypto_bls_fp2_mul_fp",
        "crypto_bls_fp2_mul_nr",
        "crypto_bls_fp2_mul_nr_compat",
        "crypto_bls_fp2_inverse",
        "crypto_bls_fp2_sqrt",
        "crypto_bls_fp2_sign_bit",
        "crypto_bls_g2_double",
        "crypto_bls_g2_add",
        "crypto_bls_g2_neg",
        "crypto_bls_g2_mul",
        "crypto_bls_g2_affine",
        "crypto_bls_g2_in_subgroup",
        "crypto_bls_g2_uncompress",
        "crypto_bls_fp6_add",
        "crypto_bls_fp6_sub",
        "crypto_bls_fp6_neg",
        "crypto_bls_fp6_mul",
        "crypto_bls_fp6_mul_v",
        "crypto_bls_fp6_inverse",
        "crypto_bls_fp12_mul",
        "crypto_bls_fp12_square",
        "crypto_bls_fp12_mul_line",
        "crypto_bls_fp12_conjugate",
        "crypto_bls_fp12_inverse",
        "crypto_bls_fp12_frobenius",
        "crypto_bls_fp12_cyclotomic_square",
        "crypto_bls_fp12_cyclotomic_pow",
        "crypto_bls_miller_double",
        "crypto_bls_miller_add",
        "crypto_bls_miller_loop",
        "crypto_bls_final_exponentiation",
        "crypto_bls_pairing_check",
    ),
)


def check_bls_g1_neg_artifacts(build, nm, root):
    from check_bls_g1_neg_linked_images import check
    result = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(result) != expected:
        raise ValueError("BLS G1 neg requires seven baseline and six accelerated images")
    return result


class BlsG1NegProof(Proof):
    @property
    def claims(self):
        roots = {"ARM64": "ARM64Actual", "RISCV64": "RISCV64Actual", "X86_64": "X86Profiles.Baseline"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_g1_neg":
                  f"Crypto.BlsG1Neg.{roots[isa]}.bls_g1_neg.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86Profiles.Accelerated" if isa == "X86_64" else roots[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                "crypto_bls_g1_neg": f"Crypto.BlsG1Neg.{variant}.bls_g1_neg.equal"}}
        return claims


BLS_G1_NEG = BlsG1NegProof(
    "bls-g1-neg", "BlsG1Neg", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_neg",), check_bls_g1_neg_artifacts, KECCAK.targets,
    module="BlsG1NegCanonicalEqual", review_name="bls-g1-neg",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_double_artifacts(build, nm, root):
    from check_bls_g1_double_standard_images import check
    result = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(result) != expected:
        raise ValueError("BLS G1 double requires seven baseline and six accelerated images")
    return result


class BlsG1DoubleProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64", "X86_64": "X86_64", "RISCV64": "RISCV64"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_g1_double":
                  f"Crypto.BlsG1Double.Standard.{suffix[isa]}.Ambient.bls_g1_double.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.ADX" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                "crypto_bls_g1_double": f"Crypto.BlsG1Double.Standard.{variant}.Ambient.bls_g1_double.equal"}}
        return claims


BLS_G1_DOUBLE = BlsG1DoubleProof(
    "bls-g1-double", "BlsG1Double", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_double",), check_bls_g1_double_artifacts, KECCAK.targets,
    module="BlsG1DoubleCanonicalEqual", review_name="bls-g1-double",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_mul_artifacts(build, nm, root):
    from check_bls_g1_mul_standard_profiles import check
    return check(build, nm, root)


class BlsG1MulProof(Proof):
    @property
    def claims(self):
        roots = {
            "ARM64": "ARM64.Standard",
            "RISCV64": "Standard.RISCV64",
            "X86_64": "Standard.X86_64",
        }
        claims = {}
        for target, (isa, profile) in self.targets.items():
            name = f"Crypto.BlsG1Mul.{roots[isa]}"
            claims[target] = {"profile": profile, "theorems": {"crypto_bls_g1_mul": name + ".ambient.equal"}}
            if isa != "RISCV64":
                accelerated = name + ".ADX" if isa == "X86_64" else name
                claims[target + "-sha"] = {
                    "profile": profile + " accelerated",
                    "theorems": {"crypto_bls_g1_mul": accelerated + ".ambient.equal"},
                }
        return claims


BLS_G1_MUL = BlsG1MulProof(
    "bls-g1-mul", "BlsG1Mul", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_mul",), check_bls_g1_mul_artifacts, KECCAK.targets,
    module="BlsG1MulEqual", review_name="bls-g1-mul",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_uncompress_artifacts(build, nm, root):
    from check_bls_g1_uncompress_linked_images import check
    return check(build, nm, root)


class BlsUncompressProof(Proof):
    @property
    def claims(self):
        claims = {}
        for target, (isa, profile) in self.targets.items():
            namespace = f"Crypto.{self.namespace}.{isa}"
            claims[target] = {
                "profile": profile,
                "theorems": {self.functions[0]: namespace + ".image.equal"},
            }
            if isa != "RISCV64":
                accelerated = namespace + ".ADX" if isa == "X86_64" else namespace
                claims[target + "-sha"] = {
                    "profile": profile + " accelerated",
                    "theorems": {self.functions[0]: accelerated + ".image.equal"},
                }
        return claims


BLS_G1_UNCOMPRESS = BlsUncompressProof(
    "bls-g1-uncompress", "BlsG1Uncompress", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_uncompress",), check_bls_g1_uncompress_artifacts, KECCAK.targets,
    module="BlsG1UncompressEqual", review_name="bls-g1-uncompress",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_add_artifacts(build, nm, root):
    from check_bls_g1_add_standard_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G1 add requires seven baseline and six accelerated images")
    return result


class BlsG1AddProof(Proof):
    @property
    def claims(self):
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_g1_add":
                  f"Crypto.BlsG1Add.Standard.{isa}.Ambient.bls_g1_add.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                variant = "X86_64.ADX" if isa == "X86_64" else isa
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                    "crypto_bls_g1_add": f"Crypto.BlsG1Add.Standard.{variant}.Ambient.bls_g1_add.equal"}}
        return claims


BLS_G1_ADD = BlsG1AddProof(
    "bls-g1-add", "BlsG1Add", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_add",), check_bls_g1_add_artifacts, KECCAK.targets,
    module="BlsG1AddCanonicalEqual", review_name="bls-g1-add",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_add_select_artifacts(build, nm, root):
    from check_bls_g1_add_select_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G1 selector requires seven baseline and six accelerated images")
    return result


class BlsG1AddSelectProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated",
                    "theorems": claims[target]["theorems"]}
        return claims


BLS_G1_ADD_SELECT = BlsG1AddSelectProof(
    "bls-g1-add-select", "BlsG1AddSelect", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_add_select",), check_bls_g1_add_select_artifacts, KECCAK.targets,
    module="BlsG1AddSelectEqual", review_name="bls-g1-add-select",
    result_functions=BLS_FP_NEG.result_functions,
)


class BlsNegProfilesProof(Proof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, profile) in self.targets.items():
            if isa != "RISCV64":
                claims[target + "-sha"] = {
                    "profile": profile + " accelerated",
                    "theorems": claims[target]["theorems"],
                }
        return claims


KZG_CELL_INDICES = BlsNegProfilesProof(
    "kzg-cell-indices", "KzgCellIndices", "docs/reference/kzg-cells.md", ("crypto_kzg_check_cell_indices",),
    check_kzg_cell_indices_artifacts, KECCAK.targets, module="KzgCellIndices", review_name="kzg-cell-indices",
    result_functions=(
        "crypto_kzg_compute_cells",
        "crypto_kzg_compute_cells_and_kzg_proofs",
        "crypto_kzg_verify_cell_kzg_proof_batch",
        "crypto_kzg_recover_cells_and_kzg_proofs",
        "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge",
        "crypto_kzg_fft",
        "crypto_kzg_shift_vals",
        "crypto_kzg_coset_fft",
        "crypto_kzg_eval_to_coeff",
        "crypto_kzg_extended_cells",
        "crypto_kzg_g1_fft",
        "crypto_kzg_fk20",
        "crypto_kzg_cell_challenge",
        "crypto_kzg_check_cell_indices",
        "crypto_kzg_interpolate",
    ),
)


def check_bls_g1_in_subgroup_artifacts(build, nm, root):
    from check_bls_g1_in_subgroup_linked_images import check
    return check(build, nm, root)


BLS_G1_IN_SUBGROUP = BlsNegProfilesProof(
    "bls-g1-in-subgroup", "BlsG1InSubgroup", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_in_subgroup",), check_bls_g1_in_subgroup_artifacts, KECCAK.targets,
    module="BlsG1InSubgroupEqual", review_name="bls-g1-in-subgroup",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_decode_artifacts(build, nm, root):
    from check_bls_g1_decode_linked_images import check
    return check(build, nm, root)


BLS_G1_DECODE = BlsNegProfilesProof(
    "bls-g1-decode", "BlsG1Decode", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_decode",), check_bls_g1_decode_artifacts, KECCAK.targets,
    module="BlsG1DecodeEqual", review_name="bls-g1-decode",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g2_neg_artifacts(build, nm, root):
    from check_bls_g2_neg_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    return baseline | {target + "-sha": artifact for target, artifact in accelerated.items()}


BLS_G2_NEG = BlsNegProfilesProof(
    "bls-g2-neg", "BlsG2Neg", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_neg",), check_bls_g2_neg_artifacts, KECCAK.targets,
    module="BlsG2NegEqual", review_name="bls-g2-neg",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_sub_artifacts(build, nm, root):
    from check_bls_fp_sub_linked_images import check
    return check(build, nm, root)


BLS_FP_SUB = Proof(
    "bls-fp-sub", "BlsFpSub", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_sub",), check_bls_fp_sub_artifacts, KECCAK.targets,
    module="BlsFpSubEqual", review_name="bls-fp-sub",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_add_artifacts(build, nm, root):
    from check_bls_fp_add_linked_images import check
    return check(build, nm, root)


BLS_FP_ADD = Proof(
    "bls-fp-add", "BlsFpAdd", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_add",), check_bls_fp_add_artifacts, KECCAK.targets,
    module="BlsFpAddEqual", review_name="bls-fp-add",
    result_functions=BLS_FP_NEG.result_functions,
)


class Fp2CompatProof(BlsNegProfilesProof):
    @property
    def ethlib_adapter(self):
        return "Crypto." + self.namespace.replace("Compat", "Standard") + ".ethlib_agreement"

    def check_scope(self, root):
        leaf, = self.functions
        scope = json.loads((root / "lean/verification-scope.json").read_text())
        record = scope[leaf.removeprefix("crypto_") + "_equal"]
        targets = record["targets"]
        expected = f"tests/runner/lean/Expected{self.namespace}.lean"
        if (record["proof_id"] != "equal" or record["expected_statement"] != expected or
                record["reference"]["ethlib_adapter"] != self.ethlib_adapter or
                record["image"] != f"lean/Models/{self.namespace}Image.lean" or
                {target: {"profile": row["abi"], "theorems": row["theorems"]}
                 for target, row in targets.items()} != self.claims):
            raise ValueError(f"{self.name} verification scope differs from registered claim")
        for target, row in targets.items():
            isa = next(code for arch, code in (("arm64", "ARM"), ("x86_64", "X86"), ("riscv64", "RISCV"))
                       if arch in target)
            path = f"lean/Proofs/{self.namespace}/{isa}Equal.lean"
            if row["entries"] != [leaf] or row["statement_modules"] != {leaf: path}:
                raise ValueError(f"{self.name} {target} statement module differs")

    @property
    def claims(self):
        # The legacy modules use the original stem. Keep their targets
        # separate from the input-first functions in the Standard namespace.
        claims = super().claims
        for row in claims.values():
            row["theorems"] = {fn: name.replace("_compat.equal", ".equal")
                               for fn, name in row["theorems"].items()}
        return claims


def fp2_compat_proof(op, stem):
    name = "bls-fp2-" + op.replace("_", "-") + "-compat"

    def artifacts(build, nm, root):
        from check_bls_fp2_compat_linked_images import check
        return check(op, build, nm, root)

    return Fp2CompatProof(name, stem, BLS_FP_NEG.documentation, (f"crypto_bls_fp2_{op}_compat",),
                          artifacts, KECCAK.targets, module=stem + "Equal", review_name=name,
                          result_functions=BLS_FP_NEG.result_functions)


BLS_FP2_ADD_COMPAT = fp2_compat_proof("add", "BlsFp2AddCompat")


BLS_FP2_SUB_COMPAT = fp2_compat_proof("sub", "BlsFp2SubCompat")


BLS_FP2_MUL_NR_COMPAT = fp2_compat_proof("mul_nr", "BlsFp2MulNrCompat")


class Fp2LegacyNegProof(Fp2CompatProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry, = self.functions
                theorem = f"Crypto.{self.namespace}.{isa}.bls_fp2_neg_legacy"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


def check_bls_fp2_neg_legacy_artifacts(build, nm, root):
    from check_bls_fp2_neg_legacy_linked_images import check
    return check(build, nm, root)


BLS_FP2_NEG_LEGACY = Fp2LegacyNegProof(
    "bls-fp2-neg-legacy", "BlsFp2NegLegacy", BLS_FP_NEG.documentation,
    ("crypto_bls_fp2_neg_legacy",), check_bls_fp2_neg_legacy_artifacts, KECCAK.targets,
    module="BlsFp2NegLegacyEqual", review_name="bls-fp2-neg-legacy",
    result_functions=BLS_FP_NEG.result_functions)


def check_bls_fp2_add_artifacts(build, nm, root):
    from check_bls_fp2_add_standard_linked_images import check
    return check(build, nm, root)


class BlsFp2AddProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp2_add"
                theorem = "Crypto.BlsFp2AddStandard.X86_64.bls_fp2_add"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_ADD = BlsFp2AddProof(
    "bls-fp2-add", "BlsFp2AddStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_add",), check_bls_fp2_add_artifacts, KECCAK.targets,
    module="BlsFp2AddStandardEqual", review_name="bls-fp2-add",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_sub_artifacts(build, nm, root):
    from check_bls_fp2_sub_standard_linked_images import check
    return check(build, nm, root)


class BlsFp2SubProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp2_sub"
                theorem = "Crypto.BlsFp2SubStandard.X86_64.bls_fp2_sub"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_SUB = BlsFp2SubProof(
    "bls-fp2-sub", "BlsFp2SubStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_sub",), check_bls_fp2_sub_artifacts, KECCAK.targets,
    module="BlsFp2SubStandardEqual", review_name="bls-fp2-sub",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_neg_artifacts(build, nm, root):
    from check_bls_fp2_neg_standard_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    return baseline | {target + "-sha": artifact for target, artifact in accelerated.items()}


BLS_FP2_NEG = BlsNegProfilesProof(
    "bls-fp2-neg", "BlsFp2NegStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_neg",), check_bls_fp2_neg_artifacts, KECCAK.targets,
    module="BlsFp2NegStandardEqual", review_name="bls-fp2-neg",
    result_functions=BLS_FP_NEG.result_functions,
)

def check_bls_fp6_add_artifacts(build, nm, root):
    from check_bls_fp6_add_standard_linked_images import check
    return check(build, nm, root)


class BlsFp6AddProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp6_add"
                theorem = "Crypto.BlsFp6AddStandard.X86_64.bls_fp6_add"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP6_ADD = BlsFp6AddProof(
    "bls-fp6-add", "BlsFp6AddStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_add",), check_bls_fp6_add_artifacts, KECCAK.targets,
    module="BlsFp6AddStandardEqual", review_name="bls-fp6-add",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp6_sub_artifacts(build, nm, root):
    from check_bls_fp6_sub_standard_linked_images import check
    return check(build, nm, root)


class BlsFp6SubProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp6_sub"
                theorem = "Crypto.BlsFp6SubStandard.X86_64.bls_fp6_sub"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP6_SUB = BlsFp6SubProof(
    "bls-fp6-sub", "BlsFp6SubStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_sub",), check_bls_fp6_sub_artifacts, KECCAK.targets,
    module="BlsFp6SubStandardEqual", review_name="bls-fp6-sub",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp6_neg_artifacts(build, nm, root):
    from check_bls_fp6_neg_standard_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    return baseline | {target + "-sha": artifact for target, artifact in accelerated.items()}


BLS_FP6_NEG = BlsNegProfilesProof(
    "bls-fp6-neg", "BlsFp6NegStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_neg",), check_bls_fp6_neg_artifacts, KECCAK.targets,
    module="BlsFp6NegStandardEqual", review_name="bls-fp6-neg",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_conjugate_artifacts(build, nm, root):
    from check_bls_fp12_conjugate_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    return baseline | {target + "-sha": artifact for target, artifact in accelerated.items()}


BLS_FP12_CONJUGATE = BlsNegProfilesProof(
    "bls-fp12-conjugate", "BlsFp12Conjugate", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_conjugate",), check_bls_fp12_conjugate_artifacts, KECCAK.targets,
    module="BlsFp12ConjugateEqual", review_name="bls-fp12-conjugate",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_mul_nr_artifacts(build, nm, root):
    from check_bls_fp2_mul_nr_standard_linked_images import check
    return check(build, nm, root)


class BlsFp2MulNrProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp2_mul_nr"
                theorem = "Crypto.BlsFp2MulNrStandard.X86_64.bls_fp2_mul_nr"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_MUL_NR = BlsFp2MulNrProof(
    "bls-fp2-mul-nr", "BlsFp2MulNrStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_mul_nr",), check_bls_fp2_mul_nr_artifacts, KECCAK.targets,
    module="BlsFp2MulNrStandardEqual", review_name="bls-fp2-mul-nr",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_p256_mod_mul_artifacts(build, nm, root):
    from check_p256_mod_mul_linked_images import check
    return check(build, nm, root)


P256_MOD_MUL = P256FieldProof(
    "p256-mod-mul", "P256.ModMul", "docs/reference/p256.md",
    ("crypto_p256_mod_mul",), check_p256_mod_mul_artifacts, KECCAK.targets,
    module="P256ModMulEqual", review_name="p256-mod-mul",
    result_functions=P256_MOD_ADD.result_functions,
)


def check_secp256k1_mod_mul_artifacts(build, nm, root):
    from check_secp256k1_mod_mul_linked_images import check
    return check(build, nm, root)


SECP256K1_MOD_MUL = SecpModularProof(
    "secp256k1-mod-mul", "Secp256k1.ModMul", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_mod_mul",), check_secp256k1_mod_mul_artifacts, KECCAK.targets,
    module="Secp256k1ModMul", review_name="secp256k1-mod-mul",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)


def modular_pow_artifacts(function):
    def bind(build, nm, root):
        from check_modular_pow_linked_images import check
        artifacts = check(build, nm, root)
        return {target: leaves[function] for target, leaves in artifacts.items()}
    return bind


P256_MOD_POW = SecpModularProof(
    "p256-mod-pow", "P256.ModPow", "docs/reference/p256.md",
    ("crypto_p256_mod_pow",), modular_pow_artifacts("crypto_p256_mod_pow"), KECCAK.targets,
    module="P256ModPowEqual", review_name="p256-mod-pow",
    result_functions=P256_MOD_ADD.result_functions,
)
SECP256K1_MOD_POW = SecpModularProof(
    "secp256k1-mod-pow", "Secp256k1.ModPow", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_mod_pow",), modular_pow_artifacts("crypto_secp256k1_mod_pow"), KECCAK.targets,
    module="Secp256k1ModPow", review_name="secp256k1-mod-pow",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS.update({proof.name: proof for proof in (P256_MOD_POW, SECP256K1_MOD_POW)})


def check_p256_ecdh_artifacts(build, nm, root):
    from check_p256_ecdh_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != P256_ECDH.claims.keys():
        raise ValueError("P-256 ECDH must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


P256_ECDH = BlsNegProfilesProof(
    "p256-ecdh", "P256.ECDH", "docs/reference/p256.md",
    ("crypto_p256_ecdh",), check_p256_ecdh_artifacts, KECCAK.targets,
    module="P256ECDHEqual", review_name="p256-ecdh",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_ECDH.name] = P256_ECDH


def check_p256_point_load_artifacts(build, nm, root):
    from check_p256_point_load_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != P256_POINT_LOAD.claims.keys():
        raise ValueError("P-256 point load must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


P256_POINT_LOAD = BlsNegProfilesProof(
    "p256-point-load", "P256.PointLoad", "docs/reference/p256.md",
    ("crypto_p256_point_load",), check_p256_point_load_artifacts, KECCAK.targets,
    module="P256PointLoadEqual", review_name="p256-point-load",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_POINT_LOAD.name] = P256_POINT_LOAD


class P256ProjectiveProof(SecpModularProof):
    """Projective arithmetic with the P-256 reference and all linked profiles."""


def check_p256_point_double_artifacts(build, nm, root):
    from check_p256_point_double_linked_images import check
    artifacts = check(build, nm, root, all_profiles=True)
    if artifacts.keys() != P256_POINT_DOUBLE.claims.keys():
        raise ValueError("P-256 doubling must bind all thirteen profiles")
    return artifacts


P256_POINT_DOUBLE = P256ProjectiveProof(
    "p256-point-double", "P256.PointDouble", "docs/reference/p256.md",
    ("crypto_p256_point_double",), check_p256_point_double_artifacts, KECCAK.targets,
    module="P256PointDoubleEqual", review_name="p256-point-double",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_POINT_DOUBLE.name] = P256_POINT_DOUBLE


def check_p256_point_add_artifacts(build, nm, root):
    from check_p256_point_add_linked_images import check
    artifacts = check(build, nm, root, all_profiles=True)
    if artifacts.keys() != P256_POINT_ADD.claims.keys():
        raise ValueError("P-256 addition must bind all thirteen profiles")
    return artifacts


P256_POINT_ADD = P256ProjectiveProof(
    "p256-point-add", "P256.PointAdd", "docs/reference/p256.md",
    ("crypto_p256_point_add",), check_p256_point_add_artifacts, KECCAK.targets,
    module="P256PointAddEqual", review_name="p256-point-add",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_POINT_ADD.name] = P256_POINT_ADD


def check_p256_sign_artifacts(build, nm, root):
    from check_p256_sign_linked_images import check
    artifacts = check(build, root=root, nm=nm, mutations=True)
    if artifacts.keys() != P256_SIGN.claims.keys():
        raise ValueError("p256 ECDSA must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


P256_SIGN = SecpModularProof(
    "p256-sign", "P256.Sign", "docs/reference/p256.md",
    ("crypto_p256_sign",), check_p256_sign_artifacts, KECCAK.targets,
    module="P256Sign", review_name="p256-sign",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_SIGN.name] = P256_SIGN


P256_VERIFY = SecpModularProof(
    "p256-verify", "P256.Verify", "docs/reference/p256.md",
    ("crypto_p256_verify",), check_p256_sign_artifacts, KECCAK.targets,
    module="P256Verify", review_name="p256-verify",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_VERIFY.name] = P256_VERIFY


def check_secp256k1_sign_artifacts(build, nm, root):
    from check_secp256k1_sign_linked_images import check
    artifacts = check(build, root=root, nm=nm, mutations=True)
    if artifacts.keys() != SECP256K1_SIGN.claims.keys():
        raise ValueError("secp256k1 ECDSA must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_SIGN = SecpModularProof(
    "secp256k1-sign", "Secp256k1.Sign", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_sign",), check_secp256k1_sign_artifacts, KECCAK.targets,
    module="Secp256k1Sign", review_name="secp256k1-sign",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_SIGN.name] = SECP256K1_SIGN


SECP256K1_VERIFY = SecpModularProof(
    "secp256k1-verify", "Secp256k1.Verify", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_verify",), check_secp256k1_sign_artifacts, KECCAK.targets,
    module="Secp256k1Verify", review_name="secp256k1-verify",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_VERIFY.name] = SECP256K1_VERIFY


def check_secp256k1_ecdh_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="ecdh")
    if artifacts.keys() != SECP256K1_ECDH.claims.keys():
        raise ValueError("secp256k1 ECDH must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_ECDH = SecpModularProof(
    "secp256k1-ecdh", "Secp256k1.ECDH", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_ecdh",), check_secp256k1_ecdh_artifacts, KECCAK.targets,
    module="Secp256k1ECDH", review_name="secp256k1-ecdh",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_ECDH.name] = SECP256K1_ECDH


def check_secp256k1_decompress_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="decompress")
    if artifacts.keys() != SECP256K1_DECOMPRESS.claims.keys():
        raise ValueError("secp256k1 compressed point decompression must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_DECOMPRESS = SecpModularProof(
    "secp256k1-decompress", "Secp256k1.Decompress", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_decompress",), check_secp256k1_decompress_artifacts, KECCAK.targets,
    module="Secp256k1Decompress", review_name="secp256k1-decompress",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_DECOMPRESS.name] = SECP256K1_DECOMPRESS


def check_secp256k1_lift_x_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="lift_x")
    if artifacts.keys() != SECP256K1_LIFT_X.claims.keys():
        raise ValueError("secp256k1 compressed point lift must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_LIFT_X = SecpModularProof(
    "secp256k1-lift-x", "Secp256k1.LiftX", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_lift_x",), check_secp256k1_lift_x_artifacts, KECCAK.targets,
    module="Secp256k1LiftX", review_name="secp256k1-lift-x",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_LIFT_X.name] = SECP256K1_LIFT_X


def check_secp256k1_public_key_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="public_key")
    if artifacts.keys() != SECP256K1_PUBLIC_KEY.claims.keys():
        raise ValueError("secp256k1 compressed public key derivation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_PUBLIC_KEY = SecpModularProof(
    "secp256k1-public-key", "Secp256k1.PublicKey", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_public_key",), check_secp256k1_public_key_artifacts, KECCAK.targets,
    module="Secp256k1PublicKey", review_name="secp256k1-public-key",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_PUBLIC_KEY.name] = SECP256K1_PUBLIC_KEY


def check_secp256k1_point_mul_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="mul")
    if artifacts.keys() != SECP256K1_POINT_MUL.claims.keys():
        raise ValueError("secp256k1 projective scalar multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_POINT_MUL = SecpModularProof(
    "secp256k1-point-mul", "Secp256k1.PointMul", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_point_mul",), check_secp256k1_point_mul_artifacts, KECCAK.targets,
    module="Secp256k1PointMul", review_name="secp256k1-point-mul",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_POINT_MUL.name] = SECP256K1_POINT_MUL


def check_secp256k1_point_add_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="add")
    if artifacts.keys() != SECP256K1_POINT_ADD.claims.keys():
        raise ValueError("secp256k1 projective addition must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_POINT_ADD = SecpModularProof(
    "secp256k1-point-add", "Secp256k1.PointAdd", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_point_add",), check_secp256k1_point_add_artifacts, KECCAK.targets,
    module="Secp256k1PointAdd", review_name="secp256k1-point-add",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_POINT_ADD.name] = SECP256K1_POINT_ADD


def check_secp256k1_point_double_artifacts(build, nm, root):
    from check_secp256k1_projective_linked_images import check
    artifacts = check(build, nm, root, op="double")
    if artifacts.keys() != SECP256K1_POINT_DOUBLE.claims.keys():
        raise ValueError("secp256k1 projective doubling must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_POINT_DOUBLE = SecpModularProof(
    "secp256k1-point-double", "Secp256k1.PointDouble", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_point_double",), check_secp256k1_point_double_artifacts, KECCAK.targets,
    module="Secp256k1PointDouble", review_name="secp256k1-point-double",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_POINT_DOUBLE.name] = SECP256K1_POINT_DOUBLE


def check_secp256k1_point_affine_artifacts(build, nm, root):
    from check_secp256k1_point_affine_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != SECP256K1_POINT_AFFINE.claims.keys():
        raise ValueError("secp256k1 affine conversion must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


SECP256K1_POINT_AFFINE = SecpModularProof(
    "secp256k1-point-affine", "Secp256k1.PointAffine", "docs/reference/secp256k1.md",
    ("crypto_secp256k1_point_affine",), check_secp256k1_point_affine_artifacts, KECCAK.targets,
    module="Secp256k1PointAffine", review_name="secp256k1-point-affine",
    result_functions=SECP256K1_MOD_ADD.result_functions,
)
MODULAR_PROOFS[SECP256K1_POINT_AFFINE.name] = SECP256K1_POINT_AFFINE


def check_p256_point_affine_artifacts(build, nm, root):
    from check_p256_point_affine_linked_images import check
    artifacts = check(build, nm, root, all_profiles=True)
    if artifacts.keys() != P256_POINT_AFFINE.claims.keys():
        raise ValueError("P-256 affine conversion must bind all thirteen profiles")
    return artifacts


P256_POINT_AFFINE = P256ProjectiveProof(
    "p256-point-affine", "P256.PointAffine", "docs/reference/p256.md",
    ("crypto_p256_point_affine",), check_p256_point_affine_artifacts, KECCAK.targets,
    module="P256PointAffineEqual", review_name="p256-point-affine",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_POINT_AFFINE.name] = P256_POINT_AFFINE


def check_p256_point_mul_artifacts(build, nm, root):
    from check_p256_point_mul_linked_images import check
    artifacts = check(build, nm, root, all_profiles=True)
    if artifacts.keys() != P256_POINT_MUL.claims.keys():
        raise ValueError("P-256 scalar multiplication must bind all thirteen profiles")
    return artifacts


P256_POINT_MUL = P256ProjectiveProof(
    "p256-point-mul", "P256.PointMul", "docs/reference/p256.md",
    ("crypto_p256_point_mul",), check_p256_point_mul_artifacts, KECCAK.targets,
    module="P256PointMulEqual", review_name="p256-point-mul",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_POINT_MUL.name] = P256_POINT_MUL


def check_p256_public_key_artifacts(build, nm, root):
    from check_p256_public_key_linked_images import check
    artifacts = check(build, nm, root, all_profiles=True)
    if artifacts.keys() != P256_PUBLIC_KEY.claims.keys():
        raise ValueError("P-256 public key derivation must bind all thirteen profiles")
    return artifacts


P256_PUBLIC_KEY = P256ProjectiveProof(
    "p256-public-key", "P256.PublicKey", "docs/reference/p256.md",
    ("crypto_p256_public_key",), check_p256_public_key_artifacts, KECCAK.targets,
    module="P256PublicKeyEqual", review_name="p256-public-key",
    result_functions=P256_MOD_ADD.result_functions,
)
MODULAR_PROOFS[P256_PUBLIC_KEY.name] = P256_PUBLIC_KEY


def check_bls_fp_mul_artifacts(build, nm, root):
    from check_bls_fp_mul_linked_images import check
    return check(build, nm, root)


BLS_FP_MUL = Proof(
    "bls-fp-mul", "BlsFpMul", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_mul",), check_bls_fp_mul_artifacts, KECCAK.targets,
    module="BlsFpMulEqual", review_name="bls-fp-mul",
    result_functions=BLS_FP_NEG.result_functions,
)



def check_bls_fp_add_standard_artifacts(build, nm, root):
    from check_bls_fp_add_standard_linked_images import check_all_profiles
    return check_all_profiles(build, nm, root)


class BlsFpAddStandardProof(Proof):
    @property
    def claims(self):
        suffixes = {
            "ARM64": "ARM64.Standard.Ambient",
            "RISCV64": "RISCV64.Standard.Ambient",
            "X86_64": "X86_64.Standard.Ambient",
        }
        claims = {}
        for target, (isa, profile) in self.targets.items():
            suffix = suffixes[isa]
            claims[target] = {"profile": profile, "theorems": {self.functions[0]:
                f"Crypto.BlsFpAdd.{suffix}.bls_fp_add_standard.equal"}}
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {self.functions[0]:
                    f"Crypto.BlsFpAdd.{suffix}.bls_fp_add_standard.equal"}}
        return claims


BLS_FP_ADD_STANDARD = BlsFpAddStandardProof(
    "bls-fp-add-standard", "BlsFpAdd", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_add_standard",), check_bls_fp_add_standard_artifacts, KECCAK.targets,
    module="BlsFpAddStandardEqual", review_name="bls-fp-add-standard",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_mul_standard_artifacts(build, nm, root):
    from check_bls_fp_mul_standard_images import check
    return check(build, nm, root)


class BlsFpMulStandardProof(Proof):
    @property
    def claims(self):
        suffixes = {
            "ARM64": "ARM64.StandardCall.Ambient",
            "RISCV64": "RISCV64.StandardCall.Ambient",
            "X86_64": "X86_64.StandardCall.Ambient",
        }
        claims = {}
        for target, (isa, profile) in self.targets.items():
            suffix = suffixes[isa]
            claims[target] = {"profile": profile, "theorems": {self.functions[0]:
                f"Crypto.BlsFpMul.{suffix}.bls_fp_mul_standard.equal"}}
            if isa != "RISCV64":
                fast = "X86_64.ADX.Ambient" if isa == "X86_64" else suffix
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {self.functions[0]:
                    f"Crypto.BlsFpMul.{fast}.bls_fp_mul_standard.equal"}}
        return claims


BLS_FP_MUL_STANDARD = BlsFpMulStandardProof(
    "bls-fp-mul-standard", "BlsFpMul", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_mul_standard",), check_bls_fp_mul_standard_artifacts, KECCAK.targets,
    module="BlsFpMulStandardEqual", review_name="bls-fp-mul-standard",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_sub_standard_artifacts(build, nm, root):
    from check_bls_fp_sub_standard_linked_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    expected = set(KECCAK.targets)
    if set(baseline) != expected or set(accelerated) != expected - {"linux-riscv64"}:
        raise ValueError("BLS Fp standard subtraction requires seven baseline and six accelerated images")
    return {**baseline, **{target + "-sha": value for target, value in accelerated.items()}}


class BlsFpSubStandardProof(Proof):
    @property
    def claims(self):
        claims = {}
        for target, (isa, profile) in self.targets.items():
            theorem = f"Crypto.BlsFpSub.{isa}.Standard.Ambient.bls_fp_sub_standard.equal"
            theorems = {self.functions[0]: theorem}
            claims[target] = {"profile": profile, "theorems": theorems}
            if isa != "RISCV64":
                claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": theorems}
        return claims


BLS_FP_SUB_STANDARD = BlsFpSubStandardProof(
    "bls-fp-sub-standard", "BlsFpSub", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_sub_standard",), check_bls_fp_sub_standard_artifacts, KECCAK.targets,
    module="BlsFpSubStandardEqual", review_name="bls-fp-sub-standard",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_mul_artifacts(build, nm, root):
    from check_bls_fp2_mul_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP2_MUL.claims.keys():
        raise ValueError("BLS Fp2 multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp2MulProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp2_mul"
        theorem = "Crypto.BlsFp2MulStandard.X86_64.bls_fp2_mul"
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_MUL = BlsFp2MulProof(
    "bls-fp2-mul", "BlsFp2MulStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_mul",), check_bls_fp2_mul_artifacts, KECCAK.targets,
    module="BlsFp2MulStandardEqual", review_name="bls-fp2-mul",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_square_artifacts(build, nm, root):
    from check_bls_fp2_square_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP2_SQUARE.claims.keys():
        raise ValueError("BLS Fp2 squaring must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp2SquareProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp2_square"
        theorem = "Crypto.BlsFp2SquareStandard.X86_64.bls_fp2_square"
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_SQUARE = BlsFp2SquareProof(
    "bls-fp2-square", "BlsFp2SquareStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_square",), check_bls_fp2_square_artifacts, KECCAK.targets,
    module="BlsFp2SquareStandardEqual", review_name="bls-fp2-square",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_mul_fp_artifacts(build, nm, root):
    from check_bls_fp2_mul_fp_standard_linked_images import check
    return check(build, nm, root)


class BlsFp2MulFpProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                entry = "crypto_bls_fp2_mul_fp"
                theorem = "Crypto.BlsFp2MulFpStandard.X86_64.bls_fp2_mul_fp"
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP2_MUL_FP = BlsFp2MulFpProof(
    "bls-fp2-mul-fp", "BlsFp2MulFpStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_mul_fp",), check_bls_fp2_mul_fp_artifacts, KECCAK.targets,
    module="BlsFp2MulFpStandardEqual", review_name="bls-fp2-mul-fp",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_pow_artifacts(build, nm, root):
    from check_bls_fp_pow_standard_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp power requires seven baseline and six accelerated images")
    return result


class BlsFpPowProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.Standard.Ambient", "X86_64": "X86_64.Standard.Ambient.Baseline", "RISCV64": "RISCV64.Standard.Ambient"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_pow":
                  f"Crypto.BlsFpPow.{suffix[isa]}.bls_fp_pow.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.Standard.Ambient.Accelerated" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                "crypto_bls_fp_pow": f"Crypto.BlsFpPow.{variant}.bls_fp_pow.equal"}}
        return claims


BLS_FP_POW = BlsFpPowProof(
    "bls-fp-pow", "BlsFpPow", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_pow",), check_bls_fp_pow_artifacts, KECCAK.targets,
    module="BlsFpPowStandardEqual", review_name="bls-fp-pow",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_inverse_artifacts(build, nm, root):
    from check_bls_fp_inverse_standard_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp inversion requires seven baseline and six accelerated images")
    return result


class BlsFpInverseProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.Standard.Ambient", "X86_64": "X86_64.Standard.Ambient.Baseline", "RISCV64": "RISCV64.Standard.Ambient"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_inverse":
                  f"Crypto.BlsFpInverse.{suffix[isa]}.bls_fp_inverse.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.Standard.Ambient.Accelerated" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                "crypto_bls_fp_inverse": f"Crypto.BlsFpInverse.{variant}.bls_fp_inverse.equal"}}
        return claims


BLS_FP_INVERSE = BlsFpInverseProof(
    "bls-fp-inverse", "BlsFpInverse", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_inverse",), check_bls_fp_inverse_artifacts, KECCAK.targets,
    module="BlsFpInverseStandardEqual", review_name="bls-fp-inverse",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_inverse_artifacts(build, nm, root):
    from check_bls_fp2_inverse_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP2_INVERSE.claims.keys():
        raise ValueError("BLS Fp2 inversion must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp2InverseProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp2_inverse"
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                for suffix, variant in (("", "Baseline"), ("-sha", "Accelerated")):
                    claims[target + suffix]["theorems"] = {
                        entry: f"Crypto.BlsFp2Inverse.X86_64.{variant}.bls_fp2_inverse.equal"}
        return claims


BLS_FP2_INVERSE = BlsFp2InverseProof(
    "bls-fp2-inverse", "BlsFp2Inverse", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_inverse",), check_bls_fp2_inverse_artifacts, KECCAK.targets,
    module="BlsFp2InverseEqual", review_name="bls-fp2-inverse",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_affine_artifacts(build, nm, root):
    from check_bls_g1_affine_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G1 affine conversion requires seven baseline and six accelerated images")
    return result


class BlsAffineProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.Ambient", "X86_64": "X86_64.Baseline", "RISCV64": "RISCV64.Ambient"}
        claims = {target: {"profile": profile, "theorems": {self.functions[0]:
                  f"Crypto.{self.namespace}.{suffix[isa]}.{self.name.replace('-', '_')}.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.Accelerated" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                self.functions[0]: f"Crypto.{self.namespace}.{variant}.{self.name.replace('-', '_')}.equal"}}
        return claims


BLS_G1_AFFINE = BlsAffineProof(
    "bls-g1-affine", "BlsG1Affine", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_affine",), check_bls_g1_affine_artifacts, KECCAK.targets,
    module="BlsG1AffineEqual", review_name="bls-g1-affine",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_compress_artifacts(build, nm, root):
    from check_bls_g1_compress_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G1 compression requires seven baseline and six accelerated images")
    return result


class BlsCompressProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64", "X86_64": "X86_64", "RISCV64": "RISCV64"}
        claims = {}
        for target, (isa, profile) in self.targets.items():
            theorem = f"Crypto.{self.namespace}.{suffix[isa]}.{self.functions[0].removeprefix('crypto_')}.equal"
            claims[target] = {"profile": profile, "theorems": {self.functions[0]: theorem}}
            if isa == "RISCV64":
                continue
            if isa == "X86_64":
                theorem = f"Crypto.{self.namespace}.X86_64.ADX.{self.functions[0].removeprefix('crypto_')}.equal"
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                                      "theorems": {self.functions[0]: theorem}}
        return claims


def check_bls_g2_mul_artifacts(build, nm, root):
    from check_bls_g2_mul_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 scalar multiplication requires seven baseline and six accelerated images")
    return result


class BlsG2MulProof(BlsCompressProof):
    @property
    def claims(self):
        claims = super().claims
        for claim in claims.values():
            name = claim["theorems"][self.functions[0]]
            if ".ARM64." not in name:
                claim["theorems"][self.functions[0]] = name.replace(".BlsG2Mul.", ".BlsG2Mul.Standard.")
        return claims


BLS_G2_MUL = BlsG2MulProof(
    "bls-g2-mul", "BlsG2Mul", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_mul",), check_bls_g2_mul_artifacts, KECCAK.targets,
    module="BlsG2MulEqual", review_name="bls-g2-mul",
    result_functions=BLS_FP_NEG.result_functions,
)


MODULAR_PROOFS[BLS_G2_MUL.name] = BLS_G2_MUL


def check_bls_miller_double_artifacts(build, nm, root):
    from check_bls_miller_linked_images import check
    result = check("double", build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Miller doubling requires seven baseline and six accelerated images")
    return result


BLS_MILLER_DOUBLE = BlsCompressProof(
    "bls-miller-double", "BlsMillerDouble", "docs/reference/bls12-381.md",
    ("crypto_bls_miller_double",), check_bls_miller_double_artifacts, KECCAK.targets,
    module="BlsMillerDoubleEqual", review_name="bls-miller-double",
    result_functions=BLS_FP_NEG.result_functions,
)


MODULAR_PROOFS[BLS_MILLER_DOUBLE.name] = BLS_MILLER_DOUBLE


def check_bls_miller_add_artifacts(build, nm, root):
    from check_bls_miller_linked_images import check
    result = check("add", build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Miller addition requires seven baseline and six accelerated images")
    return result


BLS_MILLER_ADD = BlsCompressProof(
    "bls-miller-add", "BlsMillerAdd", "docs/reference/bls12-381.md",
    ("crypto_bls_miller_add",), check_bls_miller_add_artifacts, KECCAK.targets,
    module="BlsMillerAddEqual", review_name="bls-miller-add",
    result_functions=BLS_FP_NEG.result_functions,
)


MODULAR_PROOFS[BLS_MILLER_ADD.name] = BLS_MILLER_ADD


def check_bls_g2_add_artifacts(build, nm, root):
    from check_bls_g2_add_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 addition requires seven baseline and six accelerated images")
    return result


BLS_G2_ADD = BlsCompressProof(
    "bls-g2-add", "BlsG2Add", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_add",), check_bls_g2_add_artifacts, KECCAK.targets,
    module="BlsG2AddEqual", review_name="bls-g2-add",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g2_double_artifacts(build, nm, root):
    from check_bls_g2_double_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 doubling requires seven baseline and six accelerated images")
    return result


BLS_G2_DOUBLE = BlsCompressProof(
    "bls-g2-double", "BlsG2Double", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_double",), check_bls_g2_double_artifacts, KECCAK.targets,
    module="BlsG2DoubleEqual", review_name="bls-g2-double",
    result_functions=BLS_FP_NEG.result_functions,
)


BLS_G1_COMPRESS = BlsCompressProof(
    "bls-g1-compress", "BlsG1Compress", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_compress",), check_bls_g1_compress_artifacts, KECCAK.targets,
    module="BlsG1CompressEqual", review_name="bls-g1-compress",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g2_compress_artifacts(build, nm, root):
    from check_bls_g2_compress_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 compression requires seven baseline and six accelerated images")
    return result


BLS_G2_COMPRESS = BlsCompressProof(
    "bls-g2-compress", "BlsG2Compress", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_compress",), check_bls_g2_compress_artifacts, KECCAK.targets,
    module="BlsG2CompressEqual", review_name="bls-g2-compress",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g2_affine_artifacts(build, nm, root):
    from check_bls_g2_affine_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 affine conversion requires seven baseline and six accelerated images")
    return result


BLS_G2_AFFINE = BlsAffineProof(
    "bls-g2-affine", "BlsG2Affine", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_affine",), check_bls_g2_affine_artifacts, KECCAK.targets,
    module="BlsG2AffineEqual", review_name="bls-g2-affine",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp6_inverse_artifacts(build, nm, root):
    from check_bls_fp6_inverse_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP6_INVERSE.claims.keys():
        raise ValueError("BLS degree-six field inversion must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp6InverseProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp6_inverse"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp6Inverse.{isa}{variant}.Ambient.bls_fp6_inverse.equal"}
        return claims


BLS_FP6_INVERSE = BlsFp6InverseProof(
    "bls-fp6-inverse", "BlsFp6Inverse", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_inverse",), check_bls_fp6_inverse_artifacts, KECCAK.targets,
    module="BlsFp6InverseEqual", review_name="bls-fp6-inverse",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_inverse_artifacts(build, nm, root):
    from check_bls_fp12_inverse_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_INVERSE.claims.keys():
        raise ValueError("BLS degree-twelve field inversion must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12InverseProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_inverse"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12Inverse.{isa}{variant}.Ambient.bls_fp12_inverse.equal"}
        return claims


BLS_FP12_INVERSE = BlsFp12InverseProof(
    "bls-fp12-inverse", "BlsFp12Inverse", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_inverse",), check_bls_fp12_inverse_artifacts, KECCAK.targets,
    module="BlsFp12InverseEqual", review_name="bls-fp12-inverse",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_sqrt_artifacts(build, nm, root):
    from check_bls_fp2_sqrt_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP2_SQRT.claims.keys():
        raise ValueError("BLS Fp2 square root must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp2SqrtProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp2_sqrt"
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                for suffix, variant in (("", "Baseline"), ("-sha", "Accelerated")):
                    claims[target + suffix]["theorems"] = {
                        entry: f"Crypto.BlsFp2Sqrt.X86_64.{variant}.bls_fp2_sqrt.equal"}
        return claims


BLS_FP2_SQRT = BlsFp2SqrtProof(
    "bls-fp2-sqrt", "BlsFp2Sqrt", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_sqrt",), check_bls_fp2_sqrt_artifacts, KECCAK.targets,
    module="BlsFp2SqrtEqual", review_name="bls-fp2-sqrt",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_g1_add_affine_artifacts(build, nm, root):
    from check_bls_g1_add_affine_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_G1_ADD_AFFINE.claims.keys():
        raise ValueError("BLS G1 affine addition must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsG1AddAffineProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_g1_add_affine"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsG1AddAffine.{isa}{variant}.Ambient.bls_g1_add_affine.equal"}
        return claims


BLS_G1_ADD_AFFINE = BlsG1AddAffineProof(
    "bls-g1-add-affine", "BlsG1AddAffine", "docs/reference/bls12-381.md",
    ("crypto_bls_g1_add_affine",), check_bls_g1_add_affine_artifacts, KECCAK.targets,
    module="BlsG1AddAffineEqual", review_name="bls-g1-add-affine",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_canonical_artifacts(build, nm, root):
    from check_bls_fp_canonical_standard_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp canonical requires seven baseline and six accelerated images")
    return result


class BlsFpCanonicalProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.StandardCall", "X86_64": "X86_64.StandardCall",
                  "RISCV64": "RISCV64.StandardCall"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_canonical":
                  f"Crypto.BlsFpCanonical.{suffix[isa]}.Ambient.bls_fp_canonical_standard.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.ADX" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                "theorems": {"crypto_bls_fp_canonical":
                    f"Crypto.BlsFpCanonical.{variant}.Ambient.bls_fp_canonical_standard.equal"}}
        return claims


BLS_FP_CANONICAL = BlsFpCanonicalProof(
    "bls-fp-canonical", "BlsFpCanonical", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_canonical",), check_bls_fp_canonical_artifacts, KECCAK.targets,
    module="BlsFpCanonicalStandardEqual", review_name="bls-fp-canonical",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_from_bytes_artifacts(build, nm, root):
    from check_bls_fp_from_bytes_standard_images import check
    baseline = check(build, nm, root)
    accelerated = check(build, nm, root, accelerated=True)
    expected = {f"{os_name}-{isa}" for os_name in ("linux", "windows", "macos")
                for isa in ("arm64", "x86_64")} | {"linux-riscv64"}
    if set(baseline) != expected or set(accelerated) != expected - {"linux-riscv64"}:
        raise ValueError("BLS Fp parser requires seven baseline and six accelerated images")
    return {**baseline, **{target + "-sha": value for target, value in accelerated.items()}}


class BlsFpFromBytesProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "StandardARM64", "X86_64": "StandardX86_64",
                  "RISCV64": "StandardRISCV64"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_from_bytes":
                  f"Crypto.BlsFpFromBytes.{suffix[isa]}.bls_fp_from_bytes_standard.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "StandardADXX86_64" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                "theorems": {"crypto_bls_fp_from_bytes":
                    f"Crypto.BlsFpFromBytes.{variant}.bls_fp_from_bytes_standard.equal"}}
        return claims


BLS_FP_FROM_BYTES = BlsFpFromBytesProof(
    "bls-fp-from-bytes", "BlsFpFromBytes", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_from_bytes",), check_bls_fp_from_bytes_artifacts, KECCAK.targets,
    module="BlsFpFromBytesEqual", review_name="bls-fp-from-bytes",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_to_bytes_artifacts(build, nm, root):
    from check_bls_fp_to_bytes_standard_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp serialization requires seven baseline and six accelerated images")
    return result


class BlsFpToBytesProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.StandardCall", "X86_64": "X86_64.StandardCall",
                  "RISCV64": "RISCV64.StandardCall"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_to_bytes":
                  f"Crypto.BlsFpToBytes.{suffix[isa]}.bls_fp_to_bytes.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.ADX" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                "theorems": {"crypto_bls_fp_to_bytes":
                    f"Crypto.BlsFpToBytes.{variant}.bls_fp_to_bytes.equal"}}
        return claims


BLS_FP_TO_BYTES = BlsFpToBytesProof(
    "bls-fp-to-bytes", "BlsFpToBytes", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_to_bytes",), check_bls_fp_to_bytes_artifacts, KECCAK.targets,
    module="BlsFpToBytesStandardEqual", review_name="bls-fp-to-bytes",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp_sign_bit_artifacts(build, nm, root):
    from check_bls_fp_sign_bit_standard_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp sign bit requires seven baseline and six accelerated images")
    return result


class BlsFpSignBitProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.StandardCall", "X86_64": "X86_64.StandardCall",
                  "RISCV64": "RISCV64.StandardCall"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_sign_bit":
                  f"Crypto.BlsFpSignBit.{suffix[isa]}.bls_fp_sign_bit_standard.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.ADX" if isa == "X86_64" else suffix[isa]
            symbol = "bls_fp_sign_bit_adx" if isa == "X86_64" else "bls_fp_sign_bit_standard"
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                "theorems": {"crypto_bls_fp_sign_bit":
                    f"Crypto.BlsFpSignBit.{variant}.{symbol}.equal"}}
        return claims


BLS_FP_SIGN_BIT = BlsFpSignBitProof(
    "bls-fp-sign-bit", "BlsFpSignBit", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_sign_bit",), check_bls_fp_sign_bit_artifacts, KECCAK.targets,
    module="BlsFpSignBitStandardEqual", review_name="bls-fp-sign-bit",
    result_functions=BLS_FP_NEG.result_functions,
)

def check_bls_fp2_sign_bit_artifacts(build, nm, root):
    from check_bls_fp2_sign_bit_standard_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Fp2 sign bit requires seven baseline and six accelerated images")
    return result


class BlsFp2SignBitProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.StandardCall", "X86_64": "X86_64.StandardCall",
                  "RISCV64": "RISCV64.StandardCall"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp2_sign_bit":
                  f"Crypto.BlsFp2SignBit.{suffix[isa]}.bls_fp2_sign_bit.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.ADX" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated",
                "theorems": {"crypto_bls_fp2_sign_bit":
                    f"Crypto.BlsFp2SignBit.{variant}.bls_fp2_sign_bit.equal"}}
        return claims


BLS_FP2_SIGN_BIT = BlsFp2SignBitProof(
    "bls-fp2-sign-bit", "BlsFp2SignBit", "docs/reference/bls12-381.md",
    ("crypto_bls_fp2_sign_bit",), check_bls_fp2_sign_bit_artifacts, KECCAK.targets,
    module="BlsFp2SignBitStandardEqual", review_name="bls-fp2-sign-bit",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp2_sgn0_artifacts(build, nm, root):
    from check_bls_fp2_sgn0_linked_images import check
    return check(build, nm, root)


class BlsFp2Sgn0Proof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                claims[target + "-sha"]["theorems"] = {
                    "crypto_bls_fp2_sgn0": "Crypto.BlsFp2Sgn0.X86_64.ADX.bls_fp2_sgn0.equal",
                }
        return claims


BLS_FP2_SGN0 = BlsFp2Sgn0Proof(
    "bls-fp2-sgn0", "BlsFp2Sgn0", "docs/reference/hash-to-curve.md",
    ("crypto_bls_fp2_sgn0",), check_bls_fp2_sgn0_artifacts, KECCAK.targets,
    module="BlsFp2Sgn0Equal", review_name="bls-fp2-sgn0",
    result_functions=(
        "crypto_bls_expand_message_xmd",
        "crypto_bls_hash_to_g2",
        "crypto_bls_xmd",
        "crypto_bls_fp_from_bytes64",
        "crypto_bls_fp2_sgn0",
        "crypto_bls_simple_swu",
        "crypto_bls_swu_g",
        "crypto_bls_iso_map_g2",
        "crypto_bls_psi",
        "crypto_bls_psi2",
        "crypto_bls_g2_mul_neg_x",
        "crypto_bls_clear_cofactor",
        "crypto_bls_hash_to_g2_point",
    ),
)


def check_bls_psi2_artifacts(build, nm, root):
    from check_bls_psi2_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS psi2 requires seven baseline and six accelerated images")
    return result


BLS_PSI2 = BlsCompressProof(
    "bls-psi2", "BlsPsi2", "docs/reference/hash-to-curve.md",
    ("crypto_bls_psi2",), check_bls_psi2_artifacts, KECCAK.targets,
    module="BlsPsi2Equal", review_name="bls-psi2",
    result_functions=BLS_FP2_SGN0.result_functions,
)


def check_bls_psi_artifacts(build, nm, root):
    from check_bls_psi_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS psi requires seven baseline and six accelerated images")
    return result


BLS_PSI = BlsCompressProof(
    "bls-psi", "BlsPsi", "docs/reference/hash-to-curve.md",
    ("crypto_bls_psi",), check_bls_psi_artifacts, KECCAK.targets,
    module="BlsPsiEqual", review_name="bls-psi",
    result_functions=BLS_FP2_SGN0.result_functions,
)


def check_bls_g2_in_subgroup_artifacts(build, nm, root):
    from check_bls_g2_in_subgroup_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 subgroup membership requires seven baseline and six accelerated images")
    return result


BLS_G2_IN_SUBGROUP = BlsCompressProof(
    "bls-g2-in-subgroup", "BlsG2InSubgroup", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_in_subgroup",), check_bls_g2_in_subgroup_artifacts, KECCAK.targets,
    module="BlsG2InSubgroupEqual", review_name="bls-g2-in-subgroup",
    result_functions=BLS_G2_MUL.result_functions,
)


MODULAR_PROOFS[BLS_G2_IN_SUBGROUP.name] = BLS_G2_IN_SUBGROUP


def check_bls_g2_uncompress_artifacts(build, nm, root):
    from check_bls_g2_uncompress_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 uncompression requires seven baseline and six accelerated images")
    return result


BLS_G2_UNCOMPRESS = BlsUncompressProof(
    "bls-g2-uncompress", "BlsG2Uncompress", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_uncompress",), check_bls_g2_uncompress_artifacts, KECCAK.targets,
    module="BlsG2UncompressEqual", review_name="bls-g2-uncompress",
    result_functions=BLS_G2_MUL.result_functions,
)


MODULAR_PROOFS[BLS_G2_UNCOMPRESS.name] = BLS_G2_UNCOMPRESS


def check_bls_g2_decode_artifacts(build, nm, root):
    from check_bls_g2_decode_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 decoding requires seven baseline and six accelerated images")
    return result


BLS_G2_DECODE = BlsCompressProof(
    "bls-g2-decode", "BlsG2Decode", "docs/reference/bls12-381.md",
    ("crypto_bls_g2_decode",), check_bls_g2_decode_artifacts, KECCAK.targets,
    module="BlsG2DecodeEqual", review_name="bls-g2-decode",
    result_functions=BLS_G2_MUL.result_functions,
)


MODULAR_PROOFS[BLS_G2_DECODE.name] = BLS_G2_DECODE


def check_bls_clear_cofactor_artifacts(build, nm, root):
    from check_bls_clear_cofactor_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 cofactor clearing requires seven baseline and six accelerated images")
    return result


BLS_CLEAR_COFACTOR = BlsCompressProof(
    "bls-clear-cofactor", "BlsClearCofactor", "docs/reference/hash-to-curve.md",
    ("crypto_bls_clear_cofactor",), check_bls_clear_cofactor_artifacts, KECCAK.targets,
    module="BlsClearCofactorEqual", review_name="bls-clear-cofactor",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_CLEAR_COFACTOR.name] = BLS_CLEAR_COFACTOR


def check_bls_g2_mul_neg_x_artifacts(build, nm, root):
    from check_bls_g2_mul_neg_x_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS G2 signed-parameter multiplication requires seven baseline and six accelerated images")
    return result


BLS_G2_MUL_NEG_X = BlsCompressProof(
    "bls-g2-mul-neg-x", "BlsG2MulNegX", "docs/reference/hash-to-curve.md",
    ("crypto_bls_g2_mul_neg_x",), check_bls_g2_mul_neg_x_artifacts, KECCAK.targets,
    module="BlsG2MulNegXEqual", review_name="bls-g2-mul-neg-x",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_G2_MUL_NEG_X.name] = BLS_G2_MUL_NEG_X


def check_bls_fp_from_bytes64_artifacts(build, nm, root):
    from check_bls_fp_from_bytes64_linked_images import check
    return check(build, nm, root)


class BlsFpFromBytes64Proof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                claims[target + "-sha"]["theorems"] = {
                    "crypto_bls_fp_from_bytes64":
                        "Crypto.BlsFpFromBytes64.X86_64.ADX.bls_fp_from_bytes64.equal",
                }
        return claims


BLS_FP_FROM_BYTES64 = BlsFpFromBytes64Proof(
    "bls-fp-from-bytes64", "BlsFpFromBytes64", "docs/reference/hash-to-curve.md",
    ("crypto_bls_fp_from_bytes64",), check_bls_fp_from_bytes64_artifacts, KECCAK.targets,
    module="BlsFpFromBytes64Equal", review_name="bls-fp-from-bytes64",
    result_functions=BLS_FP2_SGN0.result_functions,
)


def check_bls_fp_sqrt_artifacts(build, nm, root):
    from check_bls_fp_sqrt_standard_linked_images import check
    result = check(build, nm, root)
    expected = set(KECCAK.targets) | {target + "-sha" for target in KECCAK.targets if target != "linux-riscv64"}
    if set(result) != expected:
        raise ValueError("BLS Fp sqrt requires seven baseline and six accelerated images")
    return result


class BlsFpSqrtProof(Proof):
    @property
    def claims(self):
        suffix = {"ARM64": "ARM64.Standard.Ambient", "X86_64": "X86_64.Standard.Ambient.Baseline", "RISCV64": "RISCV64.Standard.Ambient"}
        claims = {target: {"profile": profile, "theorems": {"crypto_bls_fp_sqrt":
                  f"Crypto.BlsFpSqrt.{suffix[isa]}.bls_fp_sqrt.equal"}}
                  for target, (isa, profile) in self.targets.items()}
        for target, (isa, profile) in self.targets.items():
            if isa == "RISCV64":
                continue
            variant = "X86_64.Standard.Ambient.Accelerated" if isa == "X86_64" else suffix[isa]
            claims[target + "-sha"] = {"profile": profile + " accelerated", "theorems": {
                "crypto_bls_fp_sqrt": f"Crypto.BlsFpSqrt.{variant}.bls_fp_sqrt.equal"}}
        return claims


BLS_FP_SQRT = BlsFpSqrtProof(
    "bls-fp-sqrt", "BlsFpSqrt", "docs/reference/bls12-381.md",
    ("crypto_bls_fp_sqrt",), check_bls_fp_sqrt_artifacts, KECCAK.targets,
    module="BlsFpSqrtEqual", review_name="bls-fp-sqrt",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp6_mul_v_artifacts(build, nm, root):
    from check_bls_fp6_mul_v_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP6_MUL_V.claims.keys():
        raise ValueError("BLS Fp6 multiplication by v must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp6MulVProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp6_mul_v"
        theorem = "Crypto.BlsFp6MulVStandard.X86_64.bls_fp6_mul_v"
        for target, (isa, _) in self.targets.items():
            if isa == "X86_64":
                claims[target]["theorems"] = {entry: f"{theorem}.baseline"}
                claims[target + "-sha"]["theorems"] = {entry: f"{theorem}.accelerated"}
        return claims


BLS_FP6_MUL_V = BlsFp6MulVProof(
    "bls-fp6-mul-v", "BlsFp6MulVStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_mul_v",), check_bls_fp6_mul_v_artifacts, KECCAK.targets,
    module="BlsFp6MulVStandardEqual", review_name="bls-fp6-mul-v",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp6_mul_artifacts(build, nm, root):
    from check_bls_fp6_mul_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP6_MUL.claims.keys():
        raise ValueError("BLS degree-six field multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp6MulStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp6_mul"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp6MulStandard.{isa}{variant}.Ambient.bls_fp6_mul.equal"}
        return claims


BLS_FP6_MUL = BlsFp6MulStandardProof(
    "bls-fp6-mul", "BlsFp6MulStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp6_mul",), check_bls_fp6_mul_artifacts, KECCAK.targets,
    module="BlsFp6MulStandardEqual", review_name="bls-fp6-mul",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_mul_artifacts(build, nm, root):
    from check_bls_fp12_mul_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_MUL.claims.keys():
        raise ValueError("BLS degree-twelve field multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12MulStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_mul"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12MulStandard.{isa}{variant}.Ambient.bls_fp12_mul.equal"}
        return claims


BLS_FP12_MUL = BlsFp12MulStandardProof(
    "bls-fp12-mul", "BlsFp12MulStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_mul",), check_bls_fp12_mul_artifacts, KECCAK.targets,
    module="BlsFp12MulStandardEqual", review_name="bls-fp12-mul",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_square_artifacts(build, nm, root):
    from check_bls_fp12_square_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_SQUARE.claims.keys():
        raise ValueError("BLS degree-twelve field squaring must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12SquareProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_square"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12Square.{isa}{variant}.Ambient.bls_fp12_square.equal"}
        return claims


BLS_FP12_SQUARE = BlsFp12SquareProof(
    "bls-fp12-square", "BlsFp12Square", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_square",), check_bls_fp12_square_artifacts, KECCAK.targets,
    module="BlsFp12SquareEqual", review_name="bls-fp12-square",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_mul_line_artifacts(build, nm, root):
    from check_bls_fp12_mul_line_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_MUL_LINE.claims.keys():
        raise ValueError("BLS degree-twelve field sparse line multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12MulLineStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_mul_line"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12MulLineStandard.{isa}{variant}.Ambient.bls_fp12_mul_line.equal"}
        return claims


BLS_FP12_MUL_LINE = BlsFp12MulLineStandardProof(
    "bls-fp12-mul-line", "BlsFp12MulLineStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_mul_line",), check_bls_fp12_mul_line_artifacts, KECCAK.targets,
    module="BlsFp12MulLineStandardEqual", review_name="bls-fp12-mul-line",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_cyclotomic_square_artifacts(build, nm, root):
    from check_bls_fp12_cyclotomic_square_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_CYCLOTOMIC_SQUARE.claims.keys():
        raise ValueError("BLS degree-twelve field cyclotomic squaring must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12CyclotomicSquareStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_cyclotomic_square"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12CyclotomicSquareStandard.{isa}{variant}.Ambient.bls_fp12_cyclotomic_square.equal"}
        return claims


BLS_FP12_CYCLOTOMIC_SQUARE = BlsFp12CyclotomicSquareStandardProof(
    "bls-fp12-cyclotomic-square", "BlsFp12CyclotomicSquareStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_cyclotomic_square",), check_bls_fp12_cyclotomic_square_artifacts, KECCAK.targets,
    module="BlsFp12CyclotomicSquareStandardEqual", review_name="bls-fp12-cyclotomic-square",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_final_exponentiation_artifacts(build, nm, root):
    from check_bls_final_exponentiation_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FINAL_EXPONENTIATION.claims.keys():
        raise ValueError("BLS degree-twelve field final exponentiation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFinalExponentiationProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_final_exponentiation"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            namespace = ".Ambient" if isa == "X86_64" else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFinalExponentiation.{isa}{variant}{namespace}.bls_final_exponentiation.equal"}
        return claims


BLS_FINAL_EXPONENTIATION = BlsFinalExponentiationProof(
    "bls-final-exponentiation", "BlsFinalExponentiation", "docs/reference/bls12-381.md",
    ("crypto_bls_final_exponentiation",), check_bls_final_exponentiation_artifacts, KECCAK.targets,
    module="BlsFinalExponentiationEqual", review_name="bls-final-exponentiation",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_iso_map_g2_artifacts(build, nm, root):
    from check_bls_iso_map_g2_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_ISO_MAP_G2.claims.keys():
        raise ValueError("BLS G2 isogeny must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsIsoMapG2Proof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_iso_map_g2"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsIsoMapG2.{isa}{variant}.Ambient.bls_iso_map_g2.equal"}
        return claims


BLS_ISO_MAP_G2 = BlsIsoMapG2Proof(
    "bls-iso-map-g2", "BlsIsoMapG2", "docs/reference/hash-to-curve.md",
    ("crypto_bls_iso_map_g2",), check_bls_iso_map_g2_artifacts, KECCAK.targets,
    module="BlsIsoMapG2Equal", review_name="bls-iso-map-g2",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_ISO_MAP_G2.name] = BLS_ISO_MAP_G2


def check_bls_swu_g_artifacts(build, nm, root):
    from check_bls_swu_g_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_SWU_G.claims.keys():
        raise ValueError("BLS SWU polynomial must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsSwuGProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_swu_g"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsSwuG.{isa}{variant}.Ambient.bls_swu_g.equal"}
        return claims


BLS_SWU_G = BlsSwuGProof(
    "bls-swu-g", "BlsSwuG", "docs/reference/hash-to-curve.md",
    ("crypto_bls_swu_g",), check_bls_swu_g_artifacts, KECCAK.targets,
    module="BlsSwuGEqual", review_name="bls-swu-g",
    result_functions=BLS_FP2_SGN0.result_functions,
)


def check_bls_fp12_cyclotomic_pow_artifacts(build, nm, root):
    from check_bls_fp12_cyclotomic_pow_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_CYCLOTOMIC_POW.claims.keys():
        raise ValueError("BLS degree-twelve field cyclotomic exponentiation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12CyclotomicPowProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_cyclotomic_pow"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12CyclotomicPow.{isa}{variant}.Ambient.bls_fp12_cyclotomic_pow.equal"}
        return claims


BLS_FP12_CYCLOTOMIC_POW = BlsFp12CyclotomicPowProof(
    "bls-fp12-cyclotomic-pow", "BlsFp12CyclotomicPow", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_cyclotomic_pow",), check_bls_fp12_cyclotomic_pow_artifacts, KECCAK.targets,
    module="BlsFp12CyclotomicPowEqual", review_name="bls-fp12-cyclotomic-pow",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_frobenius_artifacts(build, nm, root):
    from check_bls_fp12_frobenius_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_FROBENIUS.claims.keys():
        raise ValueError("BLS degree-twelve field Frobenius must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12FrobeniusProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_frobenius"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12Frobenius.{isa}{variant}.Ambient.bls_fp12_frobenius.equal"}
        return claims


BLS_FP12_FROBENIUS = BlsFp12FrobeniusProof(
    "bls-fp12-frobenius", "BlsFp12Frobenius", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_frobenius",), check_bls_fp12_frobenius_artifacts, KECCAK.targets,
    module="BlsFp12FrobeniusEqual", review_name="bls-fp12-frobenius",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_mul_line_artifacts(build, nm, root):
    from check_bls_fp12_mul_line_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_MUL_LINE.claims.keys():
        raise ValueError("BLS degree-twelve field sparse line multiplication must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12MulLineStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_mul_line"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12MulLineStandard.{isa}{variant}.Ambient.bls_fp12_mul_line.equal"}
        return claims


BLS_FP12_MUL_LINE = BlsFp12MulLineStandardProof(
    "bls-fp12-mul-line", "BlsFp12MulLineStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_mul_line",), check_bls_fp12_mul_line_artifacts, KECCAK.targets,
    module="BlsFp12MulLineStandardEqual", review_name="bls-fp12-mul-line",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_bls_fp12_cyclotomic_square_artifacts(build, nm, root):
    from check_bls_fp12_cyclotomic_square_standard_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_FP12_CYCLOTOMIC_SQUARE.claims.keys():
        raise ValueError("BLS degree-twelve field cyclotomic Frobenius must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


class BlsFp12CyclotomicSquareStandardProof(BlsNegProfilesProof):
    @property
    def claims(self):
        claims = super().claims
        entry = "crypto_bls_fp12_cyclotomic_square"
        for target, claim in claims.items():
            isa = self.targets[target.removesuffix("-sha")][0]
            variant = ".ADX" if isa == "X86_64" and target.endswith("-sha") else ""
            claim["theorems"] = {
                entry: f"Crypto.BlsFp12CyclotomicSquareStandard.{isa}{variant}.Ambient.bls_fp12_cyclotomic_square.equal"}
        return claims


BLS_FP12_CYCLOTOMIC_SQUARE = BlsFp12CyclotomicSquareStandardProof(
    "bls-fp12-cyclotomic-square", "BlsFp12CyclotomicSquareStandard", "docs/reference/bls12-381.md",
    ("crypto_bls_fp12_cyclotomic_square",), check_bls_fp12_cyclotomic_square_artifacts, KECCAK.targets,
    module="BlsFp12CyclotomicSquareStandardEqual", review_name="bls-fp12-cyclotomic-square",
    result_functions=BLS_FP_NEG.result_functions,
)


def check_kzg_fr_sub_artifacts(build, nm, root):
    from check_kzg_fr_sub_linked_images import check
    return check(build, nm, root)


KZG_FR_SUB = KeccakProof(
    "kzg-fr-sub", "Kzg.FrSub", "docs/reference/kzg.md", ("crypto_kzg_fr_sub",),
    check_kzg_fr_sub_artifacts, KECCAK.targets, module="KzgFrSub", review_name="kzg-fr-sub",
    result_functions=(
        "crypto_kzg_trusted_setup_of_bytes",
        "crypto_kzg_blob_to_kzg_commitment",
        "crypto_kzg_compute_kzg_proof",
        "crypto_kzg_verify_kzg_proof",
        "crypto_kzg_compute_blob_kzg_proof",
        "crypto_kzg_verify_blob_kzg_proof",
        "crypto_kzg_verify_blob_kzg_proof_batch",
        "crypto_kzg_compute_challenge",
        "crypto_kzg_fr_mul",
        "crypto_kzg_fr_add",
        "crypto_kzg_fr_sub",
        "crypto_kzg_fr_neg",
        "crypto_kzg_fr_pow",
        "crypto_kzg_fr_inverse",
        "crypto_kzg_fr_from_bytes",
        "crypto_kzg_fr_from_digest",
        "crypto_kzg_fr_from_u64",
        "crypto_kzg_fr_canonical",
        "crypto_kzg_fr_to_bytes",
        "crypto_kzg_roots_of_unity",
        "crypto_kzg_bit_reversal",
        "crypto_kzg_batch_inverse",
        "crypto_kzg_blob_to_poly",
        "crypto_kzg_validate_g1",
        "crypto_kzg_challenge",
        "crypto_kzg_g1_lincomb",
        "crypto_kzg_domain",
        "crypto_kzg_evaluate",
        "crypto_kzg_quotient_in_domain",
        "crypto_kzg_proof_impl",
        "crypto_kzg_verify_impl",
    ),
)


def check_kzg_fr_add_artifacts(build, nm, root):
    from check_kzg_fr_add_linked_images import check
    return check(build, nm, root)


KZG_FR_ADD = KeccakProof(
    "kzg-fr-add", "Kzg.FrAdd", "docs/reference/kzg.md", ("crypto_kzg_fr_add",),
    check_kzg_fr_add_artifacts, KECCAK.targets, module="KzgFrAdd", review_name="kzg-fr-add",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_mul_artifacts(build, nm, root):
    from check_kzg_fr_mul_linked_images import check
    return check(build, nm, root)


KZG_FR_MUL = KeccakProof(
    "kzg-fr-mul", "Kzg.FrMul", "docs/reference/kzg.md", ("crypto_kzg_fr_mul",),
    check_kzg_fr_mul_artifacts, KECCAK.targets, module="KzgFrMul", review_name="kzg-fr-mul",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_from_digest_artifacts(build, nm, root):
    from check_kzg_fr_from_digest_linked_images import check
    return check(build, nm, root)


KZG_FR_FROM_DIGEST = KeccakProof(
    "kzg-fr-from-digest", "Kzg.FrFromDigest", "docs/reference/kzg.md", ("crypto_kzg_fr_from_digest",),
    check_kzg_fr_from_digest_artifacts, KECCAK.targets, module="KzgFrFromDigest", review_name="kzg-fr-from-digest",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_inverse_artifacts(build, nm, root):
    from check_kzg_fr_inverse_qualified_images import check
    return check(build, nm, root)


KZG_FR_INVERSE = KeccakProof(
    "kzg-fr-inverse", "Kzg.FrInverse.Qualified", "docs/reference/kzg.md", ("crypto_kzg_fr_inverse",),
    check_kzg_fr_inverse_artifacts, KECCAK.targets, module="KzgFrInverse", review_name="kzg-fr-inverse",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_roots_of_unity_artifacts(build, nm, root):
    from check_kzg_roots_of_unity_linked_images import check
    return check(build, nm, root)


KZG_ROOTS_OF_UNITY = KeccakProof(
    "kzg-roots-of-unity", "Kzg.RootsOfUnity.Qualified", "docs/reference/kzg.md", ("crypto_kzg_roots_of_unity",),
    check_kzg_roots_of_unity_artifacts, KECCAK.targets, module="KzgRootsOfUnity", review_name="kzg-roots-of-unity",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_shift_vals_artifacts(build, nm, root):
    from check_kzg_shift_vals_linked_images import check
    return check(build, nm, root)


KZG_SHIFT_VALS = BlsNegProfilesProof(
    "kzg-shift-vals", "Kzg.ShiftVals", "docs/reference/kzg-cells.md", ("crypto_kzg_shift_vals",),
    check_kzg_shift_vals_artifacts, KECCAK.targets, module="KzgShiftVals", review_name="kzg-shift-vals",
    result_functions=KZG_CELL_INDICES.result_functions,
)


def check_kzg_fr_pow_artifacts(build, nm, root):
    from check_kzg_fr_pow_linked_images import check
    return check(build, nm, root)


KZG_FR_POW = KeccakProof(
    "kzg-fr-pow", "Kzg.FrPow", "docs/reference/kzg.md", ("crypto_kzg_fr_pow",),
    check_kzg_fr_pow_artifacts, KECCAK.targets, module="KzgFrPow", review_name="kzg-fr-pow",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_to_bytes_artifacts(build, nm, root):
    from check_kzg_fr_to_bytes_linked_images import check
    return check(build, nm, root)


KZG_FR_TO_BYTES = KeccakProof(
    "kzg-fr-to-bytes", "Kzg.FrToBytes", "docs/reference/kzg.md", ("crypto_kzg_fr_to_bytes",),
    check_kzg_fr_to_bytes_artifacts, KECCAK.targets, module="KzgFrToBytes", review_name="kzg-fr-to-bytes",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_from_bytes_artifacts(build, nm, root):
    from check_kzg_fr_from_bytes_linked_images import check
    return check(build, nm, root)


KZG_FR_FROM_BYTES = KeccakProof(
    "kzg-fr-from-bytes", "Kzg.FrFromBytes", "docs/reference/kzg.md", ("crypto_kzg_fr_from_bytes",),
    check_kzg_fr_from_bytes_artifacts, KECCAK.targets, module="KzgFrFromBytes", review_name="kzg-fr-from-bytes",
    result_functions=KZG_FR_SUB.result_functions,
)

def check_bls_secret_key_artifacts(build, nm, root):
    from check_bls_secret_key_linked_images import check
    return check(build, nm, root)


BLS_SECRET_KEY = Proof(
    "bls-secret-key", "BlsSecretKey", "docs/reference/bls-signatures.md", ("crypto_bls_secret_key",),
    check_bls_secret_key_artifacts, KECCAK.targets, module="BlsSecretKey", review_name="bls-secret-key",
    result_functions=(
        "crypto_bls_sk_to_pk",
        "crypto_bls_sign",
        "crypto_bls_verify",
        "crypto_bls_aggregate",
        "crypto_bls_fast_aggregate_verify",
        "crypto_bls_key_validate",
        "crypto_bls_eth_aggregate_pubkeys",
        "crypto_bls_eth_fast_aggregate_verify",
        "crypto_bls_fast_aggregate_verify_cached",
        "crypto_bls_key_cache_fill",
        "crypto_bls_secret_key",
        "crypto_bls_key_validate_point",
        "crypto_bls_aggregate_keys",
        "crypto_bls_core_verify",
        "crypto_bls_core_verify_point",
        "crypto_bls_fast_verify",
    ),
)


def check_kzg_validate_g1_artifacts(build, nm, root):
    from check_kzg_validate_g1_linked_images import check
    return check(build, nm, root)


KZG_VALIDATE_G1 = BlsNegProfilesProof(
    "kzg-validate-g1", "KzgValidateG1", "docs/reference/kzg.md",
    ("crypto_kzg_validate_g1",), check_kzg_validate_g1_artifacts, KECCAK.targets,
    module="KzgValidateG1Equal", review_name="kzg-validate-g1",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_interpolate_artifacts(build, nm, root):
    from check_kzg_interpolate_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_INTERPOLATE.claims.keys():
        raise ValueError("KZG interpolation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_INTERPOLATE = BlsNegProfilesProof(
    "kzg-interpolate", "Kzg.Interpolate", "docs/reference/kzg-cells.md",
    ("crypto_kzg_interpolate",), check_kzg_interpolate_artifacts, KECCAK.targets,
    module="KzgInterpolateEqual", review_name="kzg-interpolate",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_INTERPOLATE.name] = KZG_INTERPOLATE


def check_kzg_compute_verify_cell_kzg_proof_batch_challenge_artifacts(build, nm, root):
    from check_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE.claims.keys():
        raise ValueError("KZG cell batch challenge must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE = BlsNegProfilesProof(
    "kzg-compute-verify-cell-kzg-proof-batch-challenge", "Kzg.ComputeVerifyCellKzgProofBatchChallenge", "docs/reference/kzg-cells.md",
    ("crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge",), check_kzg_compute_verify_cell_kzg_proof_batch_challenge_artifacts, KECCAK.targets,
    module="KzgComputeVerifyCellKzgProofBatchChallengeEqual", review_name="kzg-compute-verify-cell-kzg-proof-batch-challenge",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE.name] = KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE


def check_kzg_compute_challenge_artifacts(build, nm, root):
    from check_kzg_compute_challenge_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_CHALLENGE.claims.keys():
        raise ValueError("KZG compute challenge must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_CHALLENGE = BlsNegProfilesProof(
    "kzg-compute-challenge", "Kzg.ComputeChallenge", "docs/reference/kzg.md",
    ("crypto_kzg_compute_challenge",), check_kzg_compute_challenge_artifacts, KECCAK.targets,
    module="KzgComputeChallengeEqual", review_name="kzg-compute-challenge",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_CHALLENGE.name] = KZG_COMPUTE_CHALLENGE


def check_kzg_compute_blob_kzg_proof_artifacts(build, nm, root):
    from check_kzg_compute_blob_kzg_proof_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_BLOB_KZG_PROOF.claims.keys():
        raise ValueError("KZG blob proof must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_BLOB_KZG_PROOF = BlsNegProfilesProof(
    "kzg-compute-blob-kzg-proof", "Kzg.ComputeBlobKzgProof", "docs/reference/kzg.md",
    ("crypto_kzg_compute_blob_kzg_proof",), check_kzg_compute_blob_kzg_proof_artifacts, KECCAK.targets,
    module="KzgComputeBlobKzgProofEqual", review_name="kzg-compute-blob-kzg-proof",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_BLOB_KZG_PROOF.name] = KZG_COMPUTE_BLOB_KZG_PROOF


def check_kzg_compute_kzg_proof_artifacts(build, nm, root):
    from check_kzg_compute_kzg_proof_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_KZG_PROOF.claims.keys():
        raise ValueError("KZG point proof must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_KZG_PROOF = BlsNegProfilesProof(
    "kzg-compute-kzg-proof", "Kzg.ComputeKzgProof", "docs/reference/kzg.md",
    ("crypto_kzg_compute_kzg_proof",), check_kzg_compute_kzg_proof_artifacts, KECCAK.targets,
    module="KzgComputeKzgProofEqual", review_name="kzg-compute-kzg-proof",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_KZG_PROOF.name] = KZG_COMPUTE_KZG_PROOF


def check_kzg_blob_to_kzg_commitment_artifacts(build, nm, root):
    from check_kzg_blob_to_kzg_commitment_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_BLOB_TO_KZG_COMMITMENT.claims.keys():
        raise ValueError("KZG blob commitment must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_BLOB_TO_KZG_COMMITMENT = BlsNegProfilesProof(
    "kzg-blob-to-kzg-commitment", "Kzg.BlobToKzgCommitment", "docs/reference/kzg.md",
    ("crypto_kzg_blob_to_kzg_commitment",), check_kzg_blob_to_kzg_commitment_artifacts, KECCAK.targets,
    module="KzgBlobToKzgCommitmentEqual", review_name="kzg-blob-to-kzg-commitment",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_BLOB_TO_KZG_COMMITMENT.name] = KZG_BLOB_TO_KZG_COMMITMENT


def check_kzg_compute_cells_and_kzg_proofs_artifacts(build, nm, root):
    from check_kzg_compute_cells_and_kzg_proofs_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_CELLS_AND_KZG_PROOFS.claims.keys():
        raise ValueError("KZG compute cells and KZG proofs must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_CELLS_AND_KZG_PROOFS = BlsNegProfilesProof(
    "kzg-compute-cells-and-kzg-proofs", "Kzg.ComputeCellsAndKzgProofs", "docs/reference/kzg-cells.md",
    ("crypto_kzg_compute_cells_and_kzg_proofs",), check_kzg_compute_cells_and_kzg_proofs_artifacts, KECCAK.targets,
    module="KzgComputeCellsAndKzgProofsEqual", review_name="kzg-compute-cells-and-kzg-proofs",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_CELLS_AND_KZG_PROOFS.name] = KZG_COMPUTE_CELLS_AND_KZG_PROOFS


def check_kzg_compute_cells_artifacts(build, nm, root):
    from check_kzg_compute_cells_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COMPUTE_CELLS.claims.keys():
        raise ValueError("KZG compute cells must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COMPUTE_CELLS = BlsNegProfilesProof(
    "kzg-compute-cells", "Kzg.ComputeCells", "docs/reference/kzg-cells.md",
    ("crypto_kzg_compute_cells",), check_kzg_compute_cells_artifacts, KECCAK.targets,
    module="KzgComputeCellsEqual", review_name="kzg-compute-cells",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_COMPUTE_CELLS.name] = KZG_COMPUTE_CELLS


def check_kzg_extended_cells_artifacts(build, nm, root):
    from check_kzg_extended_cells_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_EXTENDED_CELLS.claims.keys():
        raise ValueError("KZG extended cells must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_EXTENDED_CELLS = BlsNegProfilesProof(
    "kzg-extended-cells", "Kzg.ExtendedCells", "docs/reference/kzg-cells.md",
    ("crypto_kzg_extended_cells",), check_kzg_extended_cells_artifacts, KECCAK.targets,
    module="KzgExtendedCellsEqual", review_name="kzg-extended-cells",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_EXTENDED_CELLS.name] = KZG_EXTENDED_CELLS


def check_kzg_coset_fft_artifacts(build, nm, root):
    from check_kzg_coset_fft_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_COSET_FFT.claims.keys():
        raise ValueError("KZG coset FFT must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_COSET_FFT = BlsNegProfilesProof(
    "kzg-coset-fft", "Kzg.CosetFft", "docs/reference/kzg-cells.md",
    ("crypto_kzg_coset_fft",), check_kzg_coset_fft_artifacts, KECCAK.targets,
    module="KzgCosetFftEqual", review_name="kzg-coset-fft",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_COSET_FFT.name] = KZG_COSET_FFT


def check_kzg_eval_to_coeff_artifacts(build, nm, root):
    from check_kzg_eval_to_coeff_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_EVAL_TO_COEFF.claims.keys():
        raise ValueError("KZG evaluation to coefficients must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_EVAL_TO_COEFF = BlsNegProfilesProof(
    "kzg-eval-to-coeff", "Kzg.EvalToCoeff", "docs/reference/kzg-cells.md",
    ("crypto_kzg_eval_to_coeff",), check_kzg_eval_to_coeff_artifacts, KECCAK.targets,
    module="KzgEvalToCoeffEqual", review_name="kzg-eval-to-coeff",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_EVAL_TO_COEFF.name] = KZG_EVAL_TO_COEFF


def check_kzg_g1_lincomb_artifacts(build, nm, root):
    from check_kzg_g1_lincomb_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_G1_LINCOMB.claims.keys():
        raise ValueError("KZG G1 linear combination must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_G1_LINCOMB = BlsNegProfilesProof(
    "kzg-g1-lincomb", "Kzg.G1Lincomb", "docs/reference/kzg.md",
    ("crypto_kzg_g1_lincomb",), check_kzg_g1_lincomb_artifacts, KECCAK.targets,
    module="KzgG1LincombEqual", review_name="kzg-g1-lincomb",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_G1_LINCOMB.name] = KZG_G1_LINCOMB


def check_kzg_g1_fft_artifacts(build, nm, root):
    from check_kzg_g1_fft_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_G1_FFT.claims.keys():
        raise ValueError("KZG G1 FFT must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_G1_FFT = BlsNegProfilesProof(
    "kzg-g1-fft", "Kzg.G1Fft", "docs/reference/kzg-cells.md",
    ("crypto_kzg_g1_fft",), check_kzg_g1_fft_artifacts, KECCAK.targets,
    module="KzgG1FftEqual", review_name="kzg-g1-fft",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_G1_FFT.name] = KZG_G1_FFT


def check_kzg_fft_artifacts(build, nm, root):
    from check_kzg_fft_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_FFT.claims.keys():
        raise ValueError("KZG FFT must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_FFT = BlsNegProfilesProof(
    "kzg-fft", "Kzg.Fft", "docs/reference/kzg-cells.md",
    ("crypto_kzg_fft",), check_kzg_fft_artifacts, KECCAK.targets,
    module="KzgFftEqual", review_name="kzg-fft",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_FFT.name] = KZG_FFT


def check_kzg_fk20_artifacts(build, nm, root):
    from check_kzg_fk20_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_FK20.claims.keys():
        raise ValueError("KZG FK20 must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_FK20 = BlsNegProfilesProof(
    "kzg-fk20", "Kzg.Fk20", "docs/reference/kzg-cells.md",
    ("crypto_kzg_fk20",), check_kzg_fk20_artifacts, KECCAK.targets,
    module="KzgFk20Equal", review_name="kzg-fk20",
    result_functions=KZG_CELL_INDICES.result_functions,
)


MODULAR_PROOFS[KZG_FK20.name] = KZG_FK20


def check_kzg_proof_impl_artifacts(build, nm, root):
    from check_kzg_proof_impl_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_PROOF_IMPL.claims.keys():
        raise ValueError("KZG proof implementation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_PROOF_IMPL = BlsNegProfilesProof(
    "kzg-proof-impl", "Kzg.ProofImpl", "docs/reference/kzg.md",
    ("crypto_kzg_proof_impl",), check_kzg_proof_impl_artifacts, KECCAK.targets,
    module="KzgProofImplEqual", review_name="kzg-proof-impl",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_PROOF_IMPL.name] = KZG_PROOF_IMPL


def check_kzg_evaluate_artifacts(build, nm, root):
    from check_kzg_evaluate_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_EVALUATE.claims.keys():
        raise ValueError("KZG evaluation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_EVALUATE = BlsNegProfilesProof(
    "kzg-evaluate", "Kzg.Evaluate", "docs/reference/kzg.md",
    ("crypto_kzg_evaluate",), check_kzg_evaluate_artifacts, KECCAK.targets,
    module="KzgEvaluateEqual", review_name="kzg-evaluate",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_EVALUATE.name] = KZG_EVALUATE


def check_kzg_quotient_in_domain_artifacts(build, nm, root):
    from check_kzg_quotient_in_domain_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_QUOTIENT_IN_DOMAIN.claims.keys():
        raise ValueError("KZG in-domain quotient must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_QUOTIENT_IN_DOMAIN = BlsNegProfilesProof(
    "kzg-quotient-in-domain", "Kzg.QuotientInDomain", "docs/reference/kzg.md",
    ("crypto_kzg_quotient_in_domain",), check_kzg_quotient_in_domain_artifacts, KECCAK.targets,
    module="KzgQuotientInDomainEqual", review_name="kzg-quotient-in-domain",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_QUOTIENT_IN_DOMAIN.name] = KZG_QUOTIENT_IN_DOMAIN


def check_kzg_batch_inverse_artifacts(build, nm, root):
    from check_kzg_batch_inverse_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != KZG_BATCH_INVERSE.claims.keys():
        raise ValueError("KZG batch inverse must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


KZG_BATCH_INVERSE = BlsNegProfilesProof(
    "kzg-batch-inverse", "Kzg.BatchInverse", "docs/reference/kzg.md",
    ("crypto_kzg_batch_inverse",), check_kzg_batch_inverse_artifacts, KECCAK.targets,
    module="KzgBatchInverseEqual", review_name="kzg-batch-inverse",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_BATCH_INVERSE.name] = KZG_BATCH_INVERSE


def check_bls_key_cache_fill_artifacts(build, nm, root):
    from check_bls_key_cache_fill_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_KEY_CACHE_FILL.claims.keys():
        raise ValueError("BLS key cache fill must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


BLS_KEY_CACHE_FILL = BlsNegProfilesProof(
    "bls-key-cache-fill", "BlsKeyCacheFill", "docs/reference/bls-signatures.md",
    ("crypto_bls_key_cache_fill",), check_bls_key_cache_fill_artifacts, KECCAK.targets,
    module="BlsKeyCacheFillEqual", review_name="bls-key-cache-fill",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_KEY_CACHE_FILL.name] = BLS_KEY_CACHE_FILL


def check_bls_eth_aggregate_pubkeys_artifacts(build, nm, root):
    from check_bls_eth_aggregate_pubkeys_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_ETH_AGGREGATE_PUBKEYS.claims.keys():
        raise ValueError("BLS compressed public key aggregation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


BLS_ETH_AGGREGATE_PUBKEYS = BlsNegProfilesProof(
    "bls-eth-aggregate-pubkeys", "BlsEthAggregatePubkeys", "docs/reference/bls-signatures.md",
    ("crypto_bls_eth_aggregate_pubkeys",), check_bls_eth_aggregate_pubkeys_artifacts, KECCAK.targets,
    module="BlsEthAggregatePubkeysEqual", review_name="bls-eth-aggregate-pubkeys",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_ETH_AGGREGATE_PUBKEYS.name] = BLS_ETH_AGGREGATE_PUBKEYS


def check_bls_aggregate_keys_artifacts(build, nm, root):
    from check_bls_aggregate_keys_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_AGGREGATE_KEYS.claims.keys():
        raise ValueError("BLS public key aggregation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


BLS_AGGREGATE_KEYS = BlsNegProfilesProof(
    "bls-aggregate-keys", "BlsAggregateKeys", "docs/reference/bls-signatures.md",
    ("crypto_bls_aggregate_keys",), check_bls_aggregate_keys_artifacts, KECCAK.targets,
    module="BlsAggregateKeysEqual", review_name="bls-aggregate-keys",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_AGGREGATE_KEYS.name] = BLS_AGGREGATE_KEYS


def check_bls_xmd_artifacts(build, nm, root):
    from check_bls_xmd_linked_images import check
    result = check(build, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS XMD requires seven baseline and six accelerated images")
    return result


BLS_XMD = BlsNegProfilesProof(
    "bls-xmd", "BlsXmd", "docs/reference/hash-to-curve.md",
    ("crypto_bls_xmd",), check_bls_xmd_artifacts, KECCAK.targets,
    module="BlsXmdEqual", review_name="bls-xmd",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_XMD.name] = BLS_XMD


BLS_EXPAND_MESSAGE_XMD = BlsNegProfilesProof(
    "bls-expand-message-xmd", "BlsExpandMessageXmd", "docs/reference/hash-to-curve.md",
    ("crypto_bls_expand_message_xmd",), check_bls_xmd_artifacts, KECCAK.targets,
    module="BlsExpandMessageXmdEqual", review_name="bls-expand-message-xmd",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_EXPAND_MESSAGE_XMD.name] = BLS_EXPAND_MESSAGE_XMD


def check_bls_fast_verify_artifacts(build, nm, root):
    from check_bls_fast_verify_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS fast verification requires seven baseline and six accelerated images")
    return result


BLS_FAST_VERIFY = BlsCompressProof(
    "bls-fast-verify", "BlsFastVerify", "docs/reference/bls-signatures.md",
    ("crypto_bls_fast_verify",), check_bls_fast_verify_artifacts, KECCAK.targets,
    module="BlsFastVerifyEqual", review_name="bls-fast-verify",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_FAST_VERIFY.name] = BLS_FAST_VERIFY


def check_kzg_verify_blob_kzg_proof_artifacts(build, nm, root):
    from check_kzg_verify_blob_kzg_proof_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("KZG blob verification requires seven baseline and six accelerated images")
    return result


KZG_VERIFY_BLOB_KZG_PROOF = BlsCompressProof(
    "kzg-verify-blob-kzg-proof", "Kzg.VerifyBlobKzgProof", "docs/reference/kzg.md",
    ("crypto_kzg_verify_blob_kzg_proof",), check_kzg_verify_blob_kzg_proof_artifacts, KECCAK.targets,
    module="KzgVerifyBlobKzgProofEqual", review_name="kzg-verify-blob-kzg-proof",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_VERIFY_BLOB_KZG_PROOF.name] = KZG_VERIFY_BLOB_KZG_PROOF


class KzgBatchProof(BlsCompressProof):
    @property
    def stem(self):
        return self.module.removesuffix("Equal")

    def check_scope(self, root):
        from kzg_batch_evidence import check_scope
        check_scope(root, self)


def check_kzg_verify_blob_kzg_proof_batch_artifacts(build, nm, root):
    from check_kzg_batch_linked_images import check
    return check(root=root, build=build, stem="KzgVerifyBlobKzgProofBatch")


KZG_VERIFY_BLOB_KZG_PROOF_BATCH = KzgBatchProof(
    "kzg-verify-blob-kzg-proof-batch", "Kzg.VerifyBlobKzgProofBatch", "docs/reference/kzg.md",
    ("crypto_kzg_verify_blob_kzg_proof_batch",), check_kzg_verify_blob_kzg_proof_batch_artifacts,
    KECCAK.targets, module="KzgVerifyBlobKzgProofBatchEqual", review_name="kzg-verify-blob-kzg-proof-batch",
    result_functions=KZG_FR_SUB.result_functions,
)
MODULAR_PROOFS[KZG_VERIFY_BLOB_KZG_PROOF_BATCH.name] = KZG_VERIFY_BLOB_KZG_PROOF_BATCH

def check_kzg_verify_cell_kzg_proof_batch_artifacts(build, nm, root):
    from check_kzg_batch_linked_images import check
    return check(root=root, build=build, stem="KzgVerifyCellKzgProofBatch")


KZG_VERIFY_CELL_KZG_PROOF_BATCH = KzgBatchProof(
    "kzg-verify-cell-kzg-proof-batch", "Kzg.VerifyCellKzgProofBatch", "docs/reference/kzg-cells.md",
    ("crypto_kzg_verify_cell_kzg_proof_batch",), check_kzg_verify_cell_kzg_proof_batch_artifacts,
    KECCAK.targets, module="KzgVerifyCellKzgProofBatchEqual", review_name="kzg-verify-cell-kzg-proof-batch",
    result_functions=KZG_CELL_INDICES.result_functions,
)
MODULAR_PROOFS[KZG_VERIFY_CELL_KZG_PROOF_BATCH.name] = KZG_VERIFY_CELL_KZG_PROOF_BATCH

def check_kzg_recover_cells_and_kzg_proofs_artifacts(build, nm, root):
    from check_kzg_batch_linked_images import check
    return check(root=root, build=build, stem="KzgRecoverCellsAndKzgProofs")


KZG_RECOVER_CELLS_AND_KZG_PROOFS = KzgBatchProof(
    "kzg-recover-cells-and-kzg-proofs", "Kzg.RecoverCellsAndKzgProofs", "docs/reference/kzg-cells.md",
    ("crypto_kzg_recover_cells_and_kzg_proofs",), check_kzg_recover_cells_and_kzg_proofs_artifacts,
    KECCAK.targets, module="KzgRecoverCellsAndKzgProofsEqual", review_name="kzg-recover-cells-and-kzg-proofs",
    result_functions=KZG_CELL_INDICES.result_functions,
)
MODULAR_PROOFS[KZG_RECOVER_CELLS_AND_KZG_PROOFS.name] = KZG_RECOVER_CELLS_AND_KZG_PROOFS


def check_kzg_verify_kzg_proof_artifacts(build, nm, root):
    from check_kzg_verify_kzg_proof_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("KZG proof verification requires seven baseline and six accelerated images")
    return result


KZG_VERIFY_KZG_PROOF = BlsCompressProof(
    "kzg-verify-kzg-proof", "Kzg.VerifyKzgProof", "docs/reference/kzg.md",
    ("crypto_kzg_verify_kzg_proof",), check_kzg_verify_kzg_proof_artifacts, KECCAK.targets,
    module="KzgVerifyKzgProofEqual", review_name="kzg-verify-kzg-proof",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_VERIFY_KZG_PROOF.name] = KZG_VERIFY_KZG_PROOF


def check_kzg_verify_impl_artifacts(build, nm, root):
    from check_kzg_verify_impl_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("KZG verifier requires seven baseline and six accelerated images")
    return result


KZG_VERIFY_IMPL = BlsCompressProof(
    "kzg-verify-impl", "Kzg.VerifyImpl", "docs/reference/kzg.md",
    ("crypto_kzg_verify_impl",), check_kzg_verify_impl_artifacts, KECCAK.targets,
    module="KzgVerifyImplEqual", review_name="kzg-verify-impl",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_VERIFY_IMPL.name] = KZG_VERIFY_IMPL


def check_kzg_trusted_setup_of_bytes_artifacts(build, nm, root):
    from check_kzg_trusted_setup_of_bytes_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("KZG trusted setup requires seven baseline and six accelerated images")
    return result


KZG_TRUSTED_SETUP_OF_BYTES = BlsCompressProof(
    "kzg-trusted-setup-of-bytes", "Kzg.TrustedSetupOfBytes", "docs/reference/kzg.md",
    ("crypto_kzg_trusted_setup_of_bytes",), check_kzg_trusted_setup_of_bytes_artifacts, KECCAK.targets,
    module="KzgTrustedSetupOfBytesEqual", review_name="kzg-trusted-setup-of-bytes",
    result_functions=KZG_FR_SUB.result_functions,
)


MODULAR_PROOFS[KZG_TRUSTED_SETUP_OF_BYTES.name] = KZG_TRUSTED_SETUP_OF_BYTES


def check_bls_eth_fast_aggregate_verify_artifacts(build, nm, root):
    from check_bls_eth_fast_aggregate_verify_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Ethereum fast aggregate verification requires seven baseline and six accelerated images")
    return result


BLS_ETH_FAST_AGGREGATE_VERIFY = BlsCompressProof(
    "bls-eth-fast-aggregate-verify", "BlsEthFastAggregateVerify", "docs/reference/bls-signatures.md",
    ("crypto_bls_eth_fast_aggregate_verify",), check_bls_eth_fast_aggregate_verify_artifacts, KECCAK.targets,
    module="BlsEthFastAggregateVerifyEqual", review_name="bls-eth-fast-aggregate-verify",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_ETH_FAST_AGGREGATE_VERIFY.name] = BLS_ETH_FAST_AGGREGATE_VERIFY


def check_bls_fast_aggregate_verify_cached_artifacts(build, nm, root):
    from check_bls_fast_aggregate_verify_cached_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS cached fast aggregate verification requires seven baseline and six accelerated images")
    return result


BLS_FAST_AGGREGATE_VERIFY_CACHED = BlsCompressProof(
    "bls-fast-aggregate-verify-cached", "BlsFastAggregateVerifyCached", "docs/reference/bls-signatures.md",
    ("crypto_bls_fast_aggregate_verify_cached",), check_bls_fast_aggregate_verify_cached_artifacts, KECCAK.targets,
    module="BlsFastAggregateVerifyCachedEqual", review_name="bls-fast-aggregate-verify-cached",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_FAST_AGGREGATE_VERIFY_CACHED.name] = BLS_FAST_AGGREGATE_VERIFY_CACHED


def check_bls_fast_aggregate_verify_artifacts(build, nm, root):
    from check_bls_fast_aggregate_verify_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS fast aggregate verification requires seven baseline and six accelerated images")
    return result


BLS_FAST_AGGREGATE_VERIFY = BlsCompressProof(
    "bls-fast-aggregate-verify", "BlsFastAggregateVerify", "docs/reference/bls-signatures.md",
    ("crypto_bls_fast_aggregate_verify",), check_bls_fast_aggregate_verify_artifacts, KECCAK.targets,
    module="BlsFastAggregateVerifyEqual", review_name="bls-fast-aggregate-verify",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_FAST_AGGREGATE_VERIFY.name] = BLS_FAST_AGGREGATE_VERIFY


def check_bls_verify_artifacts(build, nm, root):
    from check_bls_verify_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS verification requires seven baseline and six accelerated images")
    return result


BLS_VERIFY = BlsCompressProof(
    "bls-verify", "BlsVerify", "docs/reference/bls-signatures.md",
    ("crypto_bls_verify",), check_bls_verify_artifacts, KECCAK.targets,
    module="BlsVerifyEqual", review_name="bls-verify",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_VERIFY.name] = BLS_VERIFY


def check_bls_core_verify_artifacts(build, nm, root):
    from check_bls_core_verify_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS core verification requires seven baseline and six accelerated images")
    return result


BLS_CORE_VERIFY = BlsCompressProof(
    "bls-core-verify", "BlsCoreVerify", "docs/reference/bls-signatures.md",
    ("crypto_bls_core_verify",), check_bls_core_verify_artifacts, KECCAK.targets,
    module="BlsCoreVerifyEqual", review_name="bls-core-verify",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_CORE_VERIFY.name] = BLS_CORE_VERIFY


def check_bls_core_verify_point_artifacts(build, nm, root):
    from check_bls_core_verify_point_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS core point verification requires seven baseline and six accelerated images")
    return result


BLS_CORE_VERIFY_POINT = BlsCompressProof(
    "bls-core-verify-point", "BlsCoreVerifyPoint", "docs/reference/bls-signatures.md",
    ("crypto_bls_core_verify_point",), check_bls_core_verify_point_artifacts, KECCAK.targets,
    module="BlsCoreVerifyPointEqual", review_name="bls-core-verify-point",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_CORE_VERIFY_POINT.name] = BLS_CORE_VERIFY_POINT


def check_bls_pairing_check_artifacts(build, nm, root):
    from check_bls_pairing_check_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS pairing check requires seven baseline and six accelerated images")
    return result


BLS_PAIRING_CHECK = BlsCompressProof(
    "bls-pairing-check", "BlsPairingCheck", "docs/reference/bls12-381.md",
    ("crypto_bls_pairing_check",), check_bls_pairing_check_artifacts, KECCAK.targets,
    module="BlsPairingCheckEqual", review_name="bls-pairing-check",
    result_functions=BLS_FP_NEG.result_functions,
)


MODULAR_PROOFS[BLS_PAIRING_CHECK.name] = BLS_PAIRING_CHECK


def check_bls_miller_loop_artifacts(build, nm, root):
    from check_bls_miller_loop_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS Miller loop requires seven baseline and six accelerated images")
    return result


BLS_MILLER_LOOP = BlsCompressProof(
    "bls-miller-loop", "BlsMillerLoop", "docs/reference/bls12-381.md",
    ("crypto_bls_miller_loop",), check_bls_miller_loop_artifacts, KECCAK.targets,
    module="BlsMillerLoopEqual", review_name="bls-miller-loop",
    result_functions=BLS_FP_NEG.result_functions,
)


MODULAR_PROOFS[BLS_MILLER_LOOP.name] = BLS_MILLER_LOOP


def check_bls_sign_artifacts(build, nm, root):
    from check_bls_sign_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS signing requires seven baseline and six accelerated images")
    return result


BLS_SIGN = BlsCompressProof(
    "bls-sign", "BlsSign", "docs/reference/bls-signatures.md",
    ("crypto_bls_sign",), check_bls_sign_artifacts, KECCAK.targets,
    module="BlsSignEqual", review_name="bls-sign",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_SIGN.name] = BLS_SIGN


def check_bls_hash_to_g2_artifacts(build, nm, root):
    from check_bls_hash_to_g2_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS hash-to-G2 requires seven baseline and six accelerated images")
    return result


BLS_HASH_TO_G2 = BlsCompressProof(
    "bls-hash-to-g2", "BlsHashToG2", "docs/reference/hash-to-curve.md",
    ("crypto_bls_hash_to_g2",), check_bls_hash_to_g2_artifacts, KECCAK.targets,
    module="BlsHashToG2Equal", review_name="bls-hash-to-g2",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_HASH_TO_G2.name] = BLS_HASH_TO_G2


def check_bls_hash_to_g2_point_artifacts(build, nm, root):
    from check_bls_hash_to_g2_point_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS hash-to-G2 point requires seven baseline and six accelerated images")
    return result


BLS_HASH_TO_G2_POINT = BlsCompressProof(
    "bls-hash-to-g2-point", "BlsHashToG2Point", "docs/reference/hash-to-curve.md",
    ("crypto_bls_hash_to_g2_point",), check_bls_hash_to_g2_point_artifacts, KECCAK.targets,
    module="BlsHashToG2PointEqual", review_name="bls-hash-to-g2-point",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_HASH_TO_G2_POINT.name] = BLS_HASH_TO_G2_POINT


def check_bls_simple_swu_artifacts(build, nm, root):
    from check_bls_simple_swu_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS simple SWU requires seven baseline and six accelerated images")
    return result


BLS_SIMPLE_SWU = BlsCompressProof(
    "bls-simple-swu", "BlsSimpleSwu", "docs/reference/hash-to-curve.md",
    ("crypto_bls_simple_swu",), check_bls_simple_swu_artifacts, KECCAK.targets,
    module="BlsSimpleSwuEqual", review_name="bls-simple-swu",
    result_functions=BLS_FP2_SGN0.result_functions,
)


MODULAR_PROOFS[BLS_SIMPLE_SWU.name] = BLS_SIMPLE_SWU


def check_bls_aggregate_artifacts(build, nm, root):
    from check_bls_aggregate_linked_images import check
    result = check(build, nm, root)
    baseline = set(KECCAK.targets)
    accelerated = {target + "-sha" for target in baseline if target != "linux-riscv64"}
    if set(result) != baseline | accelerated:
        raise ValueError("BLS signature aggregation requires seven baseline and six accelerated images")
    return result


BLS_AGGREGATE = BlsCompressProof(
    "bls-aggregate", "BlsAggregate", "docs/reference/bls-signatures.md",
    ("crypto_bls_aggregate",), check_bls_aggregate_artifacts, KECCAK.targets,
    module="BlsAggregateEqual", review_name="bls-aggregate",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_AGGREGATE.name] = BLS_AGGREGATE


def check_bls_sk_to_pk_artifacts(build, nm, root):
    from check_bls_sk_to_pk_linked_images import check
    artifacts = check(build, nm, root)
    if artifacts.keys() != BLS_SK_TO_PK.claims.keys():
        raise ValueError("BLS public key derivation must bind all thirteen linked profiles")
    return json.loads(raw_json(artifacts))


BLS_SK_TO_PK = BlsCompressProof(
    "bls-sk-to-pk", "BlsSkToPk", "docs/reference/bls-signatures.md",
    ("crypto_bls_sk_to_pk",), check_bls_sk_to_pk_artifacts, KECCAK.targets,
    module="BlsSkToPkEqual", review_name="bls-sk-to-pk",
    result_functions=BLS_SECRET_KEY.result_functions,
)


MODULAR_PROOFS[BLS_SK_TO_PK.name] = BLS_SK_TO_PK


def check_bls_key_validate_point_artifacts(build, nm, root):
    from check_bls_key_validate_point_linked_images import check
    return check(build, nm, root)


BLS_KEY_VALIDATE_POINT = BlsNegProfilesProof(
    "bls-key-validate-point", "BlsKeyValidatePoint", "docs/reference/bls-signatures.md",
    ("crypto_bls_key_validate_point",), check_bls_key_validate_point_artifacts, KECCAK.targets,
    module="BlsKeyValidatePointEqual", review_name="bls-key-validate-point",
    result_functions=BLS_SECRET_KEY.result_functions,
)


def check_bls_key_validate_artifacts(build, nm, root):
    from check_bls_key_validate_linked_images import check
    return check(build, nm, root)


BLS_KEY_VALIDATE = BlsNegProfilesProof(
    "bls-key-validate", "BlsKeyValidate", "docs/reference/bls-signatures.md",
    ("crypto_bls_key_validate",), check_bls_key_validate_artifacts, KECCAK.targets,
    module="BlsKeyValidateEqual", review_name="bls-key-validate",
    result_functions=BLS_SECRET_KEY.result_functions,
)


def check_kzg_blob_to_poly_artifacts(build, nm, root):
    from check_kzg_blob_to_poly_linked_images import check
    return check(build, nm, root)


KZG_BLOB_TO_POLY = KeccakProof(
    "kzg-blob-to-poly", "Kzg.BlobToPoly", "docs/reference/kzg.md", ("crypto_kzg_blob_to_poly",),
    check_kzg_blob_to_poly_artifacts, KECCAK.targets, module="KzgBlobToPoly", review_name="kzg-blob-to-poly",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_challenge_artifacts(build, nm, root):
    from check_kzg_challenge_linked_images import check
    return check(build, nm, root)


KZG_CHALLENGE = Proof(
    "kzg-challenge", "Kzg.Challenge", "docs/reference/kzg.md", ("crypto_kzg_challenge",),
    check_kzg_challenge_artifacts, KECCAK.targets, module="KzgChallenge", review_name="kzg-challenge",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_cell_challenge_artifacts(build, nm, root):
    from check_kzg_cell_challenge_linked_images import check
    return check(build, nm, root)


KZG_CELL_CHALLENGE = Proof(
    "kzg-cell-challenge", "Kzg.CellChallenge", "docs/reference/kzg-cells.md", ("crypto_kzg_cell_challenge",),
    check_kzg_cell_challenge_artifacts, KECCAK.targets, module="KzgCellChallenge", review_name="kzg-cell-challenge",
    result_functions=KZG_CELL_INDICES.result_functions,
)


def check_kzg_fr_canonical_artifacts(build, nm, root):
    from check_kzg_fr_canonical_linked_images import check
    return check(build, nm, root)


KZG_FR_CANONICAL = KeccakProof(
    "kzg-fr-canonical", "Kzg.FrCanonical", "docs/reference/kzg.md",
    ("crypto_kzg_fr_canonical",), check_kzg_fr_canonical_artifacts, KECCAK.targets,
    module="KzgFrCanonicalEqual", review_name="kzg-fr-canonical",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_from_u64_artifacts(build, nm, root):
    from check_kzg_fr_from_u64_linked_images import check
    return check(build, nm, root)


KZG_FR_FROM_U64 = KeccakProof(
    "kzg-fr-from-u64", "Kzg.FrFromU64", "docs/reference/kzg.md", ("crypto_kzg_fr_from_u64",),
    check_kzg_fr_from_u64_artifacts, KECCAK.targets, module="KzgFrFromU64", review_name="kzg-fr-from-u64",
    result_functions=KZG_FR_SUB.result_functions,
)


def check_kzg_fr_neg_artifacts(build, nm, root):
    from check_kzg_fr_neg_linked_images import check
    return check(build, nm, root)


KZG_FR_NEG = KeccakProof(
    "kzg-fr-neg", "KzgFrNeg", "docs/reference/kzg.md",
    ("crypto_kzg_fr_neg",), check_kzg_fr_neg_artifacts, KECCAK.targets,
    module="KzgFrNegEqual", review_name="kzg-fr-neg",
    result_functions=(
        "crypto_kzg_trusted_setup_of_bytes",
        "crypto_kzg_blob_to_kzg_commitment",
        "crypto_kzg_compute_kzg_proof",
        "crypto_kzg_verify_kzg_proof",
        "crypto_kzg_compute_blob_kzg_proof",
        "crypto_kzg_verify_blob_kzg_proof",
        "crypto_kzg_verify_blob_kzg_proof_batch",
        "crypto_kzg_compute_challenge",
        "crypto_kzg_fr_mul",
        "crypto_kzg_fr_add",
        "crypto_kzg_fr_sub",
        "crypto_kzg_fr_neg",
        "crypto_kzg_fr_pow",
        "crypto_kzg_fr_inverse",
        "crypto_kzg_fr_from_bytes",
        "crypto_kzg_fr_from_digest",
        "crypto_kzg_fr_from_u64",
        "crypto_kzg_fr_canonical",
        "crypto_kzg_fr_to_bytes",
        "crypto_kzg_roots_of_unity",
        "crypto_kzg_bit_reversal",
        "crypto_kzg_batch_inverse",
        "crypto_kzg_blob_to_poly",
        "crypto_kzg_validate_g1",
        "crypto_kzg_challenge",
        "crypto_kzg_g1_lincomb",
        "crypto_kzg_domain",
        "crypto_kzg_evaluate",
        "crypto_kzg_quotient_in_domain",
        "crypto_kzg_proof_impl",
        "crypto_kzg_verify_impl",
    ),
)


def check_kzg_bit_reversal_artifacts(build, nm, root):
    from check_kzg_bit_reversal_linked_images import check
    return check(build, nm, root)


KZG_BIT_REVERSAL = KeccakProof(
    "kzg-bit-reversal", "KzgBitReversal", "docs/reference/kzg.md",
    ("crypto_kzg_bit_reversal",), check_kzg_bit_reversal_artifacts, KECCAK.targets,
    module="KzgBitReversalEqual", review_name="kzg-bit-reversal",
    result_functions=KZG_FR_NEG.result_functions,
)


def check_kzg_domain_artifacts(build, nm, root):
    from check_kzg_domain_linked_images import check
    return check(build, nm, root)


KZG_DOMAIN = KeccakProof(
    "kzg-domain", "Kzg.Domain.Qualified", "docs/reference/kzg.md",
    ("crypto_kzg_domain",), check_kzg_domain_artifacts, KECCAK.targets,
    module="KzgDomain", review_name="kzg-domain",
    result_functions=KZG_FR_NEG.result_functions,
)


def expected_statement(proof=HMAC):
    if isinstance(proof, KzgBatchProof):
        return (ROOT / f"tests/runner/lean/Expected{proof.stem}Standard.lean").read_text()
    if isinstance(proof, Fp2CompatProof):
        return (ROOT / f"tests/runner/lean/Expected{proof.namespace}.lean").read_text()
    if proof.name in {"secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        return (ROOT / f"tests/runner/lean/Expected{proof.module}.lean").read_text()
    if proof.name == "secp256k1-ecdh":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1ECDH.lean").read_text()
    if proof.name == "secp256k1-decompress":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1Decompress.lean").read_text()
    if proof.name == "secp256k1-lift-x":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1LiftX.lean").read_text()
    if proof.name == "secp256k1-public-key":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1PublicKey.lean").read_text()
    if proof.name == "secp256k1-point-mul":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1PointMul.lean").read_text()
    if proof.name == "secp256k1-point-add":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1PointAdd.lean").read_text()
    if isinstance(proof, P256ProjectiveProof):
        leaf = proof.module.removesuffix("Equal")
        return (ROOT / f"tests/runner/lean/Expected{leaf}.lean").read_text()
    if proof.name == "secp256k1-point-double":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1PointDouble.lean").read_text()
    if proof.name == "secp256k1-point-affine":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1PointAffine.lean").read_text()
    if proof.name in {"p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-mod-pow"}:
        op = proof.name.rsplit("-", 1)[1].title()
        return (ROOT / f"tests/runner/lean/ExpectedP256Mod{op}.lean").read_text()
    if proof.name == "secp256k1-mod-pow":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1ModPow.lean").read_text()
    if proof.name == "secp256k1-mod-mul":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1ModMul.lean").read_text()
    if proof.name == "secp256k1-mod-sub":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1ModSub.lean").read_text()
    if proof.name == "secp256k1-mod-add":
        return (ROOT / "tests/runner/lean/ExpectedSecp256k1ModAdd.lean").read_text()
    if proof.name == "kzg-cell-challenge":
        return (ROOT / "tests/runner/lean/ExpectedKzgCellChallenge.lean").read_text()
    if proof.name == "kzg-challenge":
        return (ROOT / "tests/runner/lean/ExpectedKzgChallenge.lean").read_text()
    if proof.name == "kzg-domain":
        return (ROOT / "tests/runner/lean/ExpectedKzgDomain.lean").read_text()
    if proof.name == "kzg-bit-reversal":
        return (ROOT / "tests/runner/lean/ExpectedKzgBitReversal.lean").read_text()
    if proof.name == "ed25519-expand":
        return (ROOT / "tests/runner/lean/ExpectedEd25519Expand.lean").read_text()
    if proof.name == "x25519":
        return (ROOT / "tests/runner/lean/ExpectedX25519.lean").read_text()
    if proof.name == "x25519-invert":
        return (ROOT / "tests/runner/lean/ExpectedX25519Invert.lean").read_text()
    if proof.name == "sha512-blocks":
        return (ROOT / "tests/runner/lean/ExpectedSHA512Blocks.lean").read_text()
    if proof.name == "sha512-update":
        return (ROOT / "tests/runner/lean/ExpectedSHA512Update.lean").read_text()
    if proof.name == "sha512-one-shot":
        return (ROOT / "tests/runner/lean/ExpectedSHA512OneShot.lean").read_text()
    if proof.name == "sha512-final":
        return (ROOT / "tests/runner/lean/ExpectedSHA512Final.lean").read_text()
    if proof.name == "sha512-init":
        return (ROOT / "tests/runner/lean/ExpectedSHA512Init.lean").read_text()
    if proof.name in {"kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul"}:
        filename = f"Expected{proof.module}.lean"
        return (ROOT / "tests/runner/lean" / filename).read_text()
    if proof.name == "kzg-fr-neg":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrNeg.lean").read_text()
    if proof.name == "x25519-cswap":
        return (ROOT / "tests/runner/lean/ExpectedX25519Cswap.lean").read_text()
    if proof.name == "x25519-mul":
        return (ROOT / "tests/runner/lean/ExpectedX25519Mul.lean").read_text()
    if proof.name == "x25519-mul-a24":
        return (ROOT / "tests/runner/lean/ExpectedX25519MulA24.lean").read_text()
    if proof.name == "x25519-sub":
        return (ROOT / "tests/runner/lean/ExpectedX25519Sub.lean").read_text()
    if proof.name == "x25519-add":
        return (ROOT / "tests/runner/lean/ExpectedX25519Add.lean").read_text()
    if proof.name == "kzg-fr-canonical":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrCanonical.lean").read_text()
    if proof.name == "kzg-fr-from-digest":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrFromDigest.lean").read_text()
    if proof.name == "kzg-fr-pow":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrPow.lean").read_text()
    if proof.name in {"kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly"}:
        return (ROOT / "tests/runner/lean" / f"Expected{proof.module}.lean").read_text()
    if proof.name == "kzg-fr-from-u64":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrFromU64.lean").read_text()
    if proof.name == "kzg-fr-from-bytes":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrFromBytes.lean").read_text()
    if proof.name == "kzg-fr-to-bytes":
        return (ROOT / "tests/runner/lean/ExpectedKzgFrToBytes.lean").read_text()
    if proof.name == "keccak-256":
        return (ROOT / "tests/runner/lean/ExpectedKeccak256.lean").read_text()
    if proof.name == "bls-fp-from-bytes64":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpFromBytes64.lean").read_text()
    if proof.name == "bls-fp2-sgn0":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2Sgn0.lean").read_text()
    if proof.name == "bls-fp12-conjugate":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12Conjugate.lean").read_text()
    if proof.name == "bls-fp6-neg":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6NegStandard.lean").read_text()
    if proof.name == "bls-g1-in-subgroup":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1InSubgroup.lean").read_text()
    if proof.name == "bls-g1-decode":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1Decode.lean").read_text()
    if proof.name == "bls-fp6-mul-v":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6MulVStandard.lean").read_text()
    if proof.name == "poly1305-emit":
        from poly1305_emit_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "poly1305":
        from poly1305_mac_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()

    if proof.name == "chacha20-aead-encrypt":
        from chacha20_aead_encrypt_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "chacha20-aead-decrypt":
        from chacha20_aead_decrypt_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "chacha20-xor":
        from chacha20_xor_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "chacha20-block":
        from chacha20_block_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "poly1305-blocks":
        from poly1305_blocks_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "poly1305-init":
        from poly1305_init_evidence import EXPECTED
        return (ROOT / EXPECTED).read_text()
    if proof.name == "bls-fp2-mul":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2MulStandard.lean").read_text()
    if proof.name == "bls-fp2-square":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2SquareStandard.lean").read_text()
    if proof.name == "kzg-shift-vals":
        return (ROOT / "tests/runner/lean/ExpectedKzgShiftVals.lean").read_text()
    if proof.name == "bls-fp2-inverse":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2Inverse.lean").read_text()
    if proof.name == "p256-ecdh":
        return (ROOT / "tests/runner/lean/ExpectedP256ECDH.lean").read_text()
    if proof.name == "p256-point-load":
        return (ROOT / "tests/runner/lean/ExpectedP256PointLoad.lean").read_text()
    if proof.name == "bls-fp2-sqrt":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2Sqrt.lean").read_text()
    if proof.name == "bls-g1-add-affine":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1AddAffine.lean").read_text()
    if proof.name == "bls-fp6-inverse":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6Inverse.lean").read_text()
    if proof.name == "bls-fp12-inverse":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12Inverse.lean").read_text()
    if proof.name == "bls-fp12-mul":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12MulStandard.lean").read_text()
    if proof.name == "bls-fp12-cyclotomic-square":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12CyclotomicSquareStandard.lean").read_text()
    if proof.name == "bls-fp12-mul-line":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12MulLineStandard.lean").read_text()
    if proof.name == "bls-final-exponentiation":
        return (ROOT / "tests/runner/lean/ExpectedBlsFinalExponentiation.lean").read_text()
    if proof.name == "kzg-interpolate":
        return (ROOT / "tests/runner/lean/ExpectedKzgInterpolate.lean").read_text()
    if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeVerifyCellKzgProofBatchChallenge.lean").read_text()
    if proof.name == "kzg-compute-challenge":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeChallenge.lean").read_text()
    if proof.name == "kzg-compute-blob-kzg-proof":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeBlobKzgProof.lean").read_text()
    if proof.name == "kzg-compute-kzg-proof":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeKzgProof.lean").read_text()
    if proof.name == "kzg-blob-to-kzg-commitment":
        return (ROOT / "tests/runner/lean/ExpectedKzgBlobToKzgCommitment.lean").read_text()
    if proof.name == "kzg-compute-cells-and-kzg-proofs":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeCellsAndKzgProofs.lean").read_text()
    if proof.name == "kzg-compute-cells":
        return (ROOT / "tests/runner/lean/ExpectedKzgComputeCells.lean").read_text()
    if proof.name == "kzg-extended-cells":
        return (ROOT / "tests/runner/lean/ExpectedKzgExtendedCells.lean").read_text()
    if proof.name == "kzg-coset-fft":
        return (ROOT / "tests/runner/lean/ExpectedKzgCosetFft.lean").read_text()
    if proof.name == "kzg-eval-to-coeff":
        return (ROOT / "tests/runner/lean/ExpectedKzgEvalToCoeff.lean").read_text()
    if proof.name == "kzg-g1-lincomb":
        return (ROOT / "tests/runner/lean/ExpectedKzgG1Lincomb.lean").read_text()
    if proof.name == "kzg-g1-fft":
        return (ROOT / "tests/runner/lean/ExpectedKzgG1Fft.lean").read_text()
    if proof.name == "kzg-fft":
        return (ROOT / "tests/runner/lean/ExpectedKzgFft.lean").read_text()
    if proof.name == "kzg-fk20":
        return (ROOT / "tests/runner/lean/ExpectedKzgFk20.lean").read_text()
    if proof.name == "kzg-proof-impl":
        return (ROOT / "tests/runner/lean/ExpectedKzgProofImpl.lean").read_text()
    if proof.name == "kzg-evaluate":
        return (ROOT / "tests/runner/lean/ExpectedKzgEvaluate.lean").read_text()
    if proof.name == "kzg-quotient-in-domain":
        return (ROOT / "tests/runner/lean/ExpectedKzgQuotientInDomain.lean").read_text()
    if proof.name == "kzg-batch-inverse":
        return (ROOT / "tests/runner/lean/ExpectedKzgBatchInverse.lean").read_text()
    if proof.name == "bls-key-cache-fill":
        return (ROOT / "tests/runner/lean/ExpectedBlsKeyCacheFill.lean").read_text()
    if proof.name == "bls-eth-aggregate-pubkeys":
        return (ROOT / "tests/runner/lean/ExpectedBlsEthAggregatePubkeys.lean").read_text()
    if proof.name == "bls-aggregate-keys":
        return (ROOT / "tests/runner/lean/ExpectedBlsAggregateKeys.lean").read_text()
    if proof.name == "bls-sk-to-pk":
        return (ROOT / "tests/runner/lean/ExpectedBlsSkToPk.lean").read_text()
    if proof.name == "bls-iso-map-g2":
        return (ROOT / "tests/runner/lean/ExpectedBlsIsoMapG2.lean").read_text()
    if proof.name == "bls-swu-g":
        return (ROOT / "tests/runner/lean/ExpectedBlsSwuG.lean").read_text()
    if proof.name == "bls-fp12-cyclotomic-pow":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12CyclotomicPow.lean").read_text()
    if proof.name == "bls-fp12-frobenius":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12Frobenius.lean").read_text()
    if proof.name == "bls-fp12-square":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp12Square.lean").read_text()
    if proof.name == "bls-fp6-mul":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6MulStandard.lean").read_text()
    if proof.name == "kzg-cell-indices":
        return (ROOT / "tests/runner/lean/ExpectedKzgCellIndices.lean").read_text()
    if proof.name == "kzg-validate-g1":
        return (ROOT / "tests/runner/lean/ExpectedKzgValidateG1.lean").read_text()
    if proof.name == "bls-key-validate-point":
        return (ROOT / "tests/runner/lean/ExpectedBlsKeyValidatePoint.lean").read_text()
    if proof.name == "bls-key-validate":
        return (ROOT / "tests/runner/lean/ExpectedBlsKeyValidate.lean").read_text()
    if proof.name == "bls-g2-neg":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2Neg.lean").read_text()
    if proof.name == "bls-fp2-mul-nr":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2MulNrStandard.lean").read_text()
    if proof.name == "bls-fp2-mul-fp":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2MulFpStandard.lean").read_text()
    if proof.name == "bls-fp6-add":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6AddStandard.lean").read_text()
    if proof.name == "bls-fp6-sub":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp6SubStandard.lean").read_text()
    if proof.name == "bls-fp2-sub":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2SubStandard.lean").read_text()
    if proof.name == "bls-fp2-add":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2AddStandard.lean").read_text()
    if proof.name == "bls-fp2-neg":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2NegStandard.lean").read_text()
    if proof.name == "ed25519-fe-add":
        return (ROOT / "tests/runner/lean/ExpectedEd25519FeAddAmbient.lean").read_text()
    if proof.name == "ed25519-fe-sub":
        return (ROOT / "tests/runner/lean/ExpectedEd25519FeSubAmbient.lean").read_text()
    if proof.name == "ed25519-fe-mul":
        return (ROOT / "tests/runner/lean/ExpectedEd25519FeMulStandard.lean").read_text()
    if proof.name == "ed25519-point-encode":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PointEncode.lean").read_text()
    if proof.name == "ed25519-point-double":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PointDouble.lean").read_text()
    if proof.name == "ed25519-point-add":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PointAdd.lean").read_text()
    if proof.name == "ed25519-point-mul":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PointMul.lean").read_text()
    if proof.name == "ed25519-sign":
        return (ROOT / "tests/runner/lean/ExpectedEd25519Sign.lean").read_text()
    if proof.name == "ed25519-verify":
        return (ROOT / "tests/runner/lean/ExpectedEd25519Verify.lean").read_text()
    if proof.name == "ed25519-hash":
        return (ROOT / "tests/runner/lean/ExpectedEd25519Hash.lean").read_text()
    if proof.name == "ed25519-public-key":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PublicKey.lean").read_text()
    if proof.name == "ed25519-point-decode":
        return (ROOT / "tests/runner/lean/ExpectedEd25519PointDecode.lean").read_text()
    if proof.name == "ed25519-fe-pow":
        return (ROOT / "tests/runner/lean/ExpectedEd25519FePowAmbient.lean").read_text()
    if proof.name == "bls-fp-add-standard":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpAddStandardAmbient.lean").read_text()
    if proof.name == "bls-fp-mul-standard":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpMulStandardAmbient.lean").read_text()
    if proof.name == "bls-fp-sub-standard":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpSubStandardAmbient.lean").read_text()
    if proof.name == "bls-fp-pow":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpPowAmbient.lean").read_text()
    if proof.name == "bls-fp-inverse":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpInverseStandard.lean").read_text()
    if proof.name == "bls-g1-affine":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1AffineStandard.lean").read_text()
    if proof.name == "bls-g2-affine":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2AffineStandard.lean").read_text()
    if proof.name == "bls-g1-compress":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1CompressStandard.lean").read_text()
    if proof.name == "bls-g2-compress":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2CompressStandard.lean").read_text()
    if proof.name == "bls-psi2":
        return (ROOT / "tests/runner/lean/ExpectedBlsPsi2Standard.lean").read_text()
    if proof.name == "bls-g2-in-subgroup":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2InSubgroupStandard.lean").read_text()
    if proof.name == "bls-g2-uncompress":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2Uncompress.lean").read_text()
    if proof.name == "bls-g2-decode":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2Decode.lean").read_text()
    if proof.name == "bls-clear-cofactor":
        return (ROOT / "tests/runner/lean/ExpectedBlsClearCofactorStandard.lean").read_text()
    if proof.name == "bls-g2-mul-neg-x":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2MulNegXStandard.lean").read_text()
    if proof.name == "bls-g2-mul":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2MulStandard.lean").read_text()
    if proof.name == "bls-miller-double":
        return (ROOT / "tests/runner/lean/ExpectedBlsMillerDoubleStandard.lean").read_text()
    if proof.name == "bls-xmd":
        return (ROOT / "tests/runner/lean/ExpectedBlsXmdStandard.lean").read_text()
    if proof.name == "bls-expand-message-xmd":
        return (ROOT / "tests/runner/lean/ExpectedBlsExpandMessageXmdStandard.lean").read_text()
    if proof.name == "bls-fast-verify":
        return (ROOT / "tests/runner/lean/ExpectedBlsFastVerifyStandard.lean").read_text()
    if proof.name == "kzg-verify-blob-kzg-proof":
        return (ROOT / "tests/runner/lean/ExpectedKzgVerifyBlobKzgProofStandard.lean").read_text()
    if proof.name == "kzg-verify-kzg-proof":
        return (ROOT / "tests/runner/lean/ExpectedKzgVerifyKzgProofStandard.lean").read_text()
    if proof.name == "kzg-verify-impl":
        return (ROOT / "tests/runner/lean/ExpectedKzgVerifyImplStandard.lean").read_text()
    if proof.name == "kzg-trusted-setup-of-bytes":
        return (ROOT / "tests/runner/lean/ExpectedKzgTrustedSetupOfBytesStandard.lean").read_text()
    if proof.name == "bls-eth-fast-aggregate-verify":
        return (ROOT / "tests/runner/lean/ExpectedBlsEthFastAggregateVerifyStandard.lean").read_text()
    if proof.name == "bls-fast-aggregate-verify-cached":
        return (ROOT / "tests/runner/lean/ExpectedBlsFastAggregateVerifyCachedStandard.lean").read_text()
    if proof.name == "bls-fast-aggregate-verify":
        return (ROOT / "tests/runner/lean/ExpectedBlsFastAggregateVerifyStandard.lean").read_text()
    if proof.name == "bls-verify":
        return (ROOT / "tests/runner/lean/ExpectedBlsVerifyStandard.lean").read_text()
    if proof.name == "bls-core-verify":
        return (ROOT / "tests/runner/lean/ExpectedBlsCoreVerifyStandard.lean").read_text()
    if proof.name == "bls-core-verify-point":
        return (ROOT / "tests/runner/lean/ExpectedBlsCoreVerifyPointStandard.lean").read_text()
    if proof.name == "bls-pairing-check":
        return (ROOT / "tests/runner/lean/ExpectedBlsPairingCheckStandard.lean").read_text()
    if proof.name == "bls-miller-loop":
        return (ROOT / "tests/runner/lean/ExpectedBlsMillerLoopStandard.lean").read_text()
    if proof.name == "bls-sign":
        return (ROOT / "tests/runner/lean/ExpectedBlsSignStandard.lean").read_text()
    if proof.name == "bls-hash-to-g2":
        return (ROOT / "tests/runner/lean/ExpectedBlsHashToG2Standard.lean").read_text()
    if proof.name == "bls-hash-to-g2-point":
        return (ROOT / "tests/runner/lean/ExpectedBlsHashToG2PointStandard.lean").read_text()
    if proof.name == "bls-simple-swu":
        return (ROOT / "tests/runner/lean/ExpectedBlsSimpleSwuStandard.lean").read_text()
    if proof.name == "bls-aggregate":
        return (ROOT / "tests/runner/lean/ExpectedBlsAggregateStandard.lean").read_text()
    if proof.name == "bls-miller-add":
        return (ROOT / "tests/runner/lean/ExpectedBlsMillerAddStandard.lean").read_text()
    if proof.name == "bls-g2-add":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2AddStandard.lean").read_text()
    if proof.name == "bls-g2-double":
        return (ROOT / "tests/runner/lean/ExpectedBlsG2DoubleStandard.lean").read_text()
    if proof.name == "bls-psi":
        return (ROOT / "tests/runner/lean/ExpectedBlsPsiStandard.lean").read_text()
    if proof.name == "bls-fp-sqrt":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpSqrtStandard.lean").read_text()
    if proof.name == "bls-fp-from-bytes":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpFromBytesAmbient.lean").read_text()
    if proof.name == "bls-fp-to-bytes":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpToBytesAmbient.lean").read_text()
    if proof.name == "bls-fp2-sign-bit":
        return (ROOT / "tests/runner/lean/ExpectedBlsFp2SignBitAmbient.lean").read_text()
    if proof.name == "bls-fp-sign-bit":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpSignBitAmbient.lean").read_text()
    if proof.name == "bls-fp-canonical":
        return (ROOT / "tests/runner/lean/ExpectedBlsFpCanonicalAmbient.lean").read_text()
    if proof.name == "bls-g1-neg":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1NegAmbient.lean").read_text()
    if proof.name == "bls-g1-add":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1AddCanonical.lean").read_text()
    if proof.name == "bls-g1-add-select":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1AddSelect.lean").read_text()
    if proof.name == "bls-g1-double":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1DoubleCanonical.lean").read_text()
    if proof.name == "bls-g1-mul":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1Mul.lean").read_text()
    if proof.name == "bls-g1-uncompress":
        return (ROOT / "tests/runner/lean/ExpectedBlsG1Uncompress.lean").read_text()
    examples = []
    theorems = dict.fromkeys(theorem for claim in proof.claims.values() for theorem in claim["theorems"].values())
    for theorem in theorems:
        requirements = theorem.removesuffix(".equal") + ".requirements"
        examples.append(f"example : Crypto.Baseline.Stateless.Equal {requirements} :=\n  {theorem}\n")
    if proof.name == "ed25519-fe-add":
        examples.append('''example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.reference a b) =
      Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (EthLib.Base.ByteOrder.ofLE a + EthLib.Base.ByteOrder.ofLE b)) :=
  Crypto.Ed25519.Add.reference_value a b

example (a b : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.reference a b) % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE a + EthLib.Base.ByteOrder.ofLE b) % (2 ^ 255 - 19) :=
  Crypto.Ed25519.Add.reference_rfc a b
''')
        for isa, cpu in (("ARM64", "Arm64.State"), ("X86_64", "X86.Cpu"), ("RISCV64", "Crypto.RISCV64.CPU")):
            n = f"Crypto.Ed25519.Add.{isa}"
            read = f"{n}.readWords out.mem ({n}.resultAddr c.cpu)" if isa == "ARM64" else f"{n}.memoryWords out ({n}.resultAddr c.cpu)"
            left = f"({n}.inputs c.cpu).1" if isa == "ARM64" else f"{n}.inputA c.cpu"
            right = f"({n}.inputs c.cpu).2" if isa == "ARM64" else f"{n}.inputB c.cpu"
            examples.append(f'''example {{base}} (c : {n}.Invocation base) (out : {cpu}) (h : {n}.Result c out) :
    EthLib.Base.ByteOrder.ofLE ({read}).bytes % (2 ^ 255 - 19) =
      (EthLib.Base.ByteOrder.ofLE ({left}).bytes + EthLib.Base.ByteOrder.ofLE ({right}).bytes) % (2 ^ 255 - 19) := h.fieldValue
''')
    if proof.name == "ed25519-fe-sub":
        examples.append('example (a b : Crypto.Reference.Curve25519Sub.FieldElement) :\n    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.reference a b) =\n      Crypto.Reference.Curve25519Sub.foldedDifference (EthLib.Base.ByteOrder.ofLE a) (EthLib.Base.ByteOrder.ofLE b) :=\n  Crypto.Ed25519.Sub.reference_value a b\n\nexample (a b : Crypto.Reference.Curve25519Sub.FieldElement) :\n    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Sub.reference a b) % (2 ^ 255 - 19) =\n      (EthLib.Base.ByteOrder.ofLE a + (2 ^ 255 - 19) - EthLib.Base.ByteOrder.ofLE b % (2 ^ 255 - 19)) % (2 ^ 255 - 19) :=\n  Crypto.Ed25519.Sub.reference_rfc a b\n')
    if proof.name == "ed25519-fe-freeze":
        examples.append("""example (input : Crypto.X25519.Add.FieldElement) :
    Crypto.Ed25519.Freeze.Canonical input (Crypto.Ed25519.Freeze.rfcFreeze input) :=
  Crypto.Ed25519.Freeze.rfcFreeze_canonical input

example (input : Crypto.X25519.Add.FieldElement) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Freeze.rfcFreeze input) =
      EthLib.Base.ByteOrder.ofLE input % (2 ^ 255 - 19) := by
  simpa [Crypto.Ed25519.Freeze.reference, Crypto.X25519.Add.modulus] using
    Crypto.Ed25519.Freeze.rfcFreeze_value input
""")
    if proof.name == "ed25519-scalar-mul":
        examples.append("""example (a b : Crypto.P256.ModMul.NumberBytes) :
    Crypto.P256.ModMul.referenceBytes Crypto.Ed25519.ScalarAdd.orderBytes a b =
      Crypto.Ed25519.ScalarMul.rfcMontgomery a b :=
  Crypto.Ed25519.ScalarMul.generic_at_order a b

example (a b : Crypto.P256.ModMul.NumberBytes) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.ScalarMul.rfcMontgomery a b) <
      Crypto.Ed25519.ScalarAdd.order := Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced a b

example : Crypto.Ed25519.ScalarAdd.order =
    2 ^ 252 + 27742317777372353535851937790883648493 := rfl

example : Crypto.Ed25519.ScalarReduce.encodeRecord.take 32 =
    Crypto.Ed25519.ScalarAdd.orderBytes.toList := Crypto.Ed25519.ScalarAdd.caller_record_is_order

example : Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul.requirements.referenceAndSafety :=
  Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul.equal.referenceAndSafety

example : Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul.requirements.referenceAndSafety :=
  Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul.equal.referenceAndSafety

example : Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul.requirements.referenceAndSafety :=
  Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul.equal.referenceAndSafety

example : Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul.requirements.publicControlAndAddresses :=
  Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul.equal.publicControlAndAddresses

example : Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul.requirements.publicControlAndAddresses :=
  Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul.equal.publicControlAndAddresses

example : Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul.requirements.publicControlAndAddresses :=
  Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul.equal.publicControlAndAddresses

example {base} (c : Crypto.Ed25519.ScalarMul.ARM64.Standard.Invocation base) (out) :
    Crypto.Ed25519.ScalarMul.ARM64.Standard.Result c out →
    Crypto.Ed25519.ScalarMul.ARM64.Standard.encodeLimbs (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (c.cpu.readReg64 .x3)) =
      Crypto.Ed25519.ScalarMul.ARM64.Standard.resultOf c := fun h => h.bytes

example {base} (c : Crypto.Ed25519.ScalarMul.X86_64.Standard.Invocation base) (out) :
    Crypto.Ed25519.ScalarMul.X86_64.Standard.Result c out →
    Crypto.Ed25519.ScalarMul.X86_64.encoded (Crypto.P256.ModMul.X86_64.readLimbs out.mem (Crypto.Ed25519.ScalarMul.X86_64.resultRegion c.cpu).base) =
      Crypto.Ed25519.ScalarMul.X86_64.expected c.cpu := fun h => h.result

example {base} (c : Crypto.Ed25519.ScalarMul.RISCV64.Standard.Invocation base) (out) :
    Crypto.Ed25519.ScalarMul.RISCV64.Standard.Result c out →
    Crypto.Ed25519.ScalarMul.RISCV64.Standard.encoded (Crypto.P256.ModAdd.RISCV64.readLimbs out.mem (Crypto.P256.ModMul.RISCV64.resultRegion (Crypto.Ed25519.ScalarMul.RISCV64.reordered c.cpu)).base) =
      Crypto.Ed25519.ScalarMul.RISCV64.Standard.expected c.cpu := fun h => h.output
""")
    if proof.name == "ed25519-scalar-reduce":
        examples.append("""example (input : Vector UInt8 64) :
    Crypto.Ed25519.ScalarReduce.reference input =
      EthLib.Base.ByteOrder.toLE 32 (EthLib.Base.ByteOrder.ofLE input %
        (2 ^ 252 + 27742317777372353535851937790883648493)) := by
  simpa [Crypto.Ed25519.ScalarReduce.rfcReduce, Crypto.Ed25519.ScalarAdd.order] using
    Crypto.Ed25519.ScalarReduce.reference_eq_rfc input

example : Crypto.Ed25519.ScalarReduce.order = Crypto.Ed25519.ScalarAdd.order :=
  Crypto.Ed25519.ScalarReduce.order_eq_rfc

example {base} (c : Crypto.Ed25519.ScalarReduce.ARM64.Invocation base) (out) :
    Crypto.Ed25519.ScalarReduce.ARM64.Result c out →
    Crypto.Ed25519.ScalarReduce.ARM64.blockAt out.mem (Crypto.Ed25519.ScalarReduce.ARM64.outputRegion c.cpu).base =
      Crypto.Ed25519.ScalarReduce.reference (Crypto.Ed25519.ScalarReduce.ARM64.inputAt c.cpu) := fun h => h.bytes

example {base} (c : Crypto.Ed25519.ScalarReduce.X86_64.Standard.Invocation base) (out) :
    Crypto.Ed25519.ScalarReduce.X86_64.Standard.Result c out →
    Crypto.Ed25519.ScalarReduce.X86_64.blockAt out.mem (Crypto.Ed25519.ScalarReduce.X86_64.outputRegion c.cpu).base =
      Crypto.Ed25519.ScalarReduce.reference (Crypto.Ed25519.ScalarReduce.X86_64.inputAt c.cpu) := fun h => h.bytes

example {base} (c : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation base) (out) :
    Crypto.Ed25519.ScalarReduce.RISCV64.Result c out →
    Crypto.Ed25519.ScalarReduce.ARM64.blockAt out.mem (Crypto.Ed25519.ScalarReduce.RISCV64.outputRegion c.cpu).base =
      Crypto.Ed25519.ScalarReduce.reference (Crypto.Ed25519.ScalarReduce.RISCV64.inputAt c.cpu) := fun h => h.bytes

set_option maxHeartbeats 6000000 in
example {base} (c : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation base) (env : c.SailEnvironment)
    (events state) : Crypto.Ed25519.ScalarReduce.RISCV64.execution c env events state →
      Crypto.P256.ModAdd.RISCV64.Linked.SailRun env.legacy.schedule 0 env.machine c.cpu events state.2 state.1 :=
  fun h => h.2.1

example {base} (c : Crypto.Ed25519.ScalarReduce.ARM64.Invocation base) (env : c.Environment)
    (events out fpcr) : Crypto.Ed25519.ScalarReduce.ARM64.execution c env events out →
      @Crypto.Ed25519.ScalarReduce.ARM64.FramedSchedule base _ env 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  fun h => h.2 fpcr

example {base} (c : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation base) (env : c.SailEnvironment)
    (events state) : Crypto.Ed25519.ScalarReduce.RISCV64.execution c env events state →
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine state.2 ∧
      Crypto.RISCV64.SailPort.readGpr state.2 3 = Crypto.RISCV64.SailPort.readGpr env.machine 3 ∧
      Crypto.RISCV64.SailPort.readGpr state.2 4 = Crypto.RISCV64.SailPort.readGpr env.machine 4 :=
  fun h => h.2.2.2
""")
    if proof.name == "ed25519-scalar-add":
        examples.append("""example (a b : Crypto.P256.ModAdd.NumberBytes) :
    Crypto.P256.ModAdd.referenceBytes a b Crypto.Ed25519.ScalarAdd.orderBytes =
      Crypto.Ed25519.ScalarAdd.rfcAdd a b :=
  Crypto.Ed25519.ScalarAdd.generic_at_order a b

example : Crypto.Ed25519.ScalarReduce.encodeRecord.take 32 =
    Crypto.Ed25519.ScalarAdd.orderBytes.toList :=
  Crypto.Ed25519.ScalarAdd.caller_record_is_order
""")
    if proof.name == "p256-public-key":
        examples.append("""example (scalar : Nat) :
    (Crypto.P256.PublicKey.derive scalar).map (fun bytes => ByteArray.mk bytes.toArray) =
      Crypto.P256.PublicKey.ethlibDerive scalar :=
  Crypto.P256.PublicKey.derive_eq_ethlib scalar
""")
    if proof.name == "p256-point-mul":
        examples.append("""example (scalar : Nat) (base : Crypto.P256.PointMul.Point)
    (hb : Crypto.P256.PointAdd.validPoint base) (hs : scalar < 2^256) :
    Crypto.P256.PointAdd.ethlibPoint (Crypto.P256.PointMul.reference scalar base) =
      EthLib.Cryptography.Secp256r1.Point.mulBits 256 scalar
        (Crypto.P256.PointAdd.ethlibPoint base) :=
  Crypto.P256.PointMul.reference_eq_ethlib_mulBits scalar base hb hs

example (scalar : EthLib.Cryptography.Secp256r1.Fn) (base : Crypto.P256.PointMul.Point)
    (hb : Crypto.P256.PointAdd.validPoint base) :
    Crypto.P256.PointAdd.ethlibPoint (Crypto.P256.PointMul.reference scalar.val base) =
      EthLib.Cryptography.Secp256r1.Point.mul scalar (Crypto.P256.PointAdd.ethlibPoint base) :=
  Crypto.P256.PointMul.reference_eq_ethlib_mul scalar base hb
""")
        return f"import Proofs.{proof.module}\nimport Proofs.P256PointMul.EthLibBridge\n\n" + "\n".join(examples)
    return f"import Proofs.{proof.module or proof.namespace}\n\n" + "\n".join(examples)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def commit(root):
    return subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()


def source_digest(root, path, proof=HMAC):
    name = path.relative_to(root).as_posix()
    if name == HMAC.documentation:
        proof = HMAC
    elif name != proof.documentation:
        return shared_digest(root, path)
    text = path.read_text(encoding="utf-8")
    results = re.search(r"^## Results\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    if results is None:
        raise ValueError(f"{proof.name} requirements need a generated Results section")
    rows = "\n".join(rf"\| {isa} \| (?:✅)? \| (?:✅)? \| (?:✅)? \| (?:✅)? \|"
                     for isa in ("x86-64", "ARM64", "RISC-V"))
    header = re.escape("| ISA | Linux | Windows | macOS | `equal` |\n|---|---|---|---|---|")
    def table(function):
        return re.escape(f"### `{function}`\n\n") + header + "\n" + rows

    functions = proof.result_functions or proof.functions
    layouts = [functions]
    if name == BLS_FP_NEG.documentation and functions == BLS_FP_NEG.result_functions:
        # The previous CI publication predates these four documented entries.
        # Only the generated tables are normalized. Their contracts stay pinned.
        previous = {"crypto_bls_fp2_add_compat", "crypto_bls_fp2_sub_compat",
                    "crypto_bls_fp2_neg_legacy", "crypto_bls_fp2_mul_nr_compat"}
        layouts.append(tuple(f for f in functions if f not in previous))
    marker = re.escape("<!-- CI generates the tick table for each function here. -->\n\n")
    if not any(re.fullmatch(marker + "\n\n".join(map(table, layout)), results.group(1).strip())
               for layout in layouts):
        raise ValueError(f"unrecognized {proof.name} Results content")
    normalized = text[:results.start(1)] + "\n<!-- generated Results tables -->\n\n" + text[results.end(1):]
    return sha256(normalized.encode())


def _regular_sources(root, paths):
    if any(path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(root) for path in paths):
        raise ValueError("proof sources must be regular files inside the checkout")


class ProofSources:
    """Read shared source bytes once during a receipt validation pass."""

    def __init__(self, root):
        self.root = root
        self._shared = None
        self._shared_lock = Lock()

    def hashes(self, proof):
        root = self.root
        with self._shared_lock:
            if self._shared is None:
                paths = set(shared_paths(root))
                for isa in ("x86_64", "riscv64"):
                    paths.update((root / f"asm/core/{isa}").rglob("*.s"))
                _regular_sources(root, paths)
                self._shared = {path.relative_to(root).as_posix(): shared_digest(root, path) for path in sorted(paths)}
        documents = {root / HMAC.documentation, root / proof.documentation}
        _regular_sources(root, documents)
        extra = set()
        if isinstance(proof, KzgBatchProof):
            extra.update(root / f"tests/runner/abi_{isa}.s" for isa in ("arm64", "x86_64", "riscv64"))
            _regular_sources(root, extra)
        if isinstance(proof, Fp2CompatProof):
            extra.add(root / "tests/runner/generate_bls_fp2_compat_proofs.py")
            extra.update(root / f"tests/runner/abi_{isa}.s" for isa in ("arm64", "x86_64", "riscv64"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-mod-add":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1ModAdd.lean", "lean/CheckModularAdd.lean", "lean/ModularAddVectors.lean",
                "check_modular_add_supporting_proofs.sh", "check_modular_add_linked_images.py",
                "check_secp256k1_mod_add_callers.py", "test_secp256k1_mod_add_callers.py",
                "check_secp256k1_mod_add_native.sh", "check_secp256k1_mod_add_vectors.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name in {"p256-sign", "p256-verify"}:
            extra.update(root / "tests/runner" / name for name in (
                f"lean/Expected{proof.module}.lean", f"lean/Check{proof.module}.lean",
                f"check_{proof.name.replace('-', '_')}_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_p256_sign_callers.py", "check_p256_public_key_linked_images.py",
                f"lean/{proof.module}Vectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_p256_sign_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "check_p256_sign_linked_images.py", "check_p256_sign_trace.py",
                "check_p256_sign_trace.sh", "p256_sign_evidence.py",
                "p256_sign_trace.c", "check_p256_point_mul_linked_images.py",
                "check_p256_point_mul_callers.py", "check_p256_point_affine_callers.py",
                "check_p256_point_load_linked_images.py", "check_p256_ecdh_linked_images.py",
                "check_hmac_key_linked_images.py", "check_hmac_entry_linked_images.py",
                "check_hmac_finish_linked_images.py", "check_hmac_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name in {"secp256k1-sign", "secp256k1-verify"}:
            extra.update(root / "tests/runner" / name for name in (
                f"lean/Expected{proof.module}.lean", f"lean/Check{proof.module}.lean",
                f"check_{proof.name.replace('-', '_')}_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_sign_callers.py", "check_p256_public_key_linked_images.py",
                f"lean/{proof.module}Vectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_secp256k1_sign_native.sh", "check_secp256k1_sign_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "check_secp256k1_sign_linked_images.py", "check_secp256k1_sign_trace.py",
                "check_secp256k1_sign_trace.sh", "secp256k1_sign_evidence.py",
                "secp256k1_sign_retry.c", "secp256k1_sign_trace.c", "secp256k1_sign_vectors.c",
                "check_hmac_key_linked_images.py", "check_hmac_entry_linked_images.py",
                "check_hmac_finish_linked_images.py", "check_hmac_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-ecdh":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1ECDH.lean", "lean/CheckSecp256k1ECDH.lean",
                "check_secp256k1_ecdh_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_ecdh_callers.py", "check_p256_public_key_linked_images.py",
                "lean/Secp256k1ECDHVectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_secp256k1_ecdh_native.sh", "check_secp256k1_ecdh_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-decompress":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1Decompress.lean", "lean/CheckSecp256k1Decompress.lean",
                "check_secp256k1_decompress_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_decompress_callers.py", "check_p256_public_key_linked_images.py",
                "lean/Secp256k1DecompressVectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_secp256k1_decompress_native.sh", "check_secp256k1_decompress_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-lift-x":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1LiftX.lean", "lean/CheckSecp256k1LiftX.lean",
                "check_secp256k1_lift_x_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_lift_x_callers.py", "check_p256_public_key_linked_images.py",
                "lean/Secp256k1LiftXVectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_secp256k1_lift_x_native.sh", "check_secp256k1_lift_x_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-public-key":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1PublicKey.lean", "lean/CheckSecp256k1PublicKey.lean",
                "check_secp256k1_public_key_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_public_key_callers.py", "check_p256_public_key_linked_images.py",
                "lean/Secp256k1PublicKeyVectors.lean", "check_secp256k1_point_affine_linked_images.py",
                "check_secp256k1_public_key_native.sh", "check_secp256k1_public_key_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-point-mul":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1PointMul.lean", "lean/CheckSecp256k1PointMul.lean",
                "check_secp256k1_point_mul_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_point_mul_callers.py",
                "check_secp256k1_point_mul_native.sh", "check_secp256k1_point_mul_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-point-add":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1PointAdd.lean", "lean/CheckSecp256k1PointAdd.lean",
                "check_secp256k1_point_add_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_point_add_callers.py",
                "check_secp256k1_point_add_native.sh", "check_secp256k1_point_add_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof is P256_PUBLIC_KEY:
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedP256PublicKey.lean", "lean/CheckP256PublicKey.lean", "lean/CheckP256PublicKeyBridge.lean",
                "lean/GenerateP256PublicKey.lean", "check_p256_public_key_vectors.py", "check_p256_key_trace.py",
                "p256_key_evidence.py", "check_p256_public_key_linked_images.py", "check_p256_public_key_supporting_proofs.sh",
                "check_p256_point_affine_linked_images.py", "check_p256_point_mul_linked_images.py",
                "check_p256_point_affine_callers.py", "check_p256_point_mul_callers.py",
                "check_p256_mod_pow_trace.py", "check_p256_point_load_linked_images.py", "p256_profile_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        elif isinstance(proof, P256ProjectiveProof):
            leaf = proof.module.removesuffix("Equal")
            stem = proof.name.replace("-", "_")
            if proof in (P256_POINT_AFFINE, P256_POINT_MUL):
                extra.update(root / "tests/runner" / name for name in (
                    f"test_{stem}_callers.py", f"check_{stem}_callers.py", "check_p256_point_affine_linked_images.py"))
            extra.update(root / "tests/runner" / name for name in (
                f"lean/Expected{leaf}.lean", f"lean/Check{leaf}.lean", f"lean/Check{leaf}EthLib.lean",
                f"lean/Generate{leaf}.lean", f"lean/{leaf}Vectors.lean", "p256_projective_evidence.py",
                f"check_{stem}_supporting_proofs.sh", f"check_{stem}_linked_images.py", f"check_{stem}_vectors.py",
                "test_p256_projective_callers.py", "check_p256_projective_trace.py", "check_p256_mod_pow_trace.py",
                "check_p256_point_load_linked_images.py", "p256_profile_images.py", "check_arm64_artifacts.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_modular_pow_linked_images.py", "check_secp256k1_mod_pow_vectors.py",
                "check_bls_fp_neg_standard_vectors.py", "check_bls_fp6_neg_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-point-double":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1PointDouble.lean", "lean/CheckSecp256k1PointDouble.lean",
                "check_secp256k1_point_double_supporting_proofs.sh", "check_secp256k1_projective_linked_images.py", "check_arm64_artifacts.py",
                "test_secp256k1_point_double_callers.py",
                "check_secp256k1_point_double_native.sh", "check_secp256k1_point_double_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-point-affine":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1PointAffine.lean", "lean/CheckSecp256k1PointAffine.lean",
                "check_secp256k1_point_affine_supporting_proofs.sh", "check_secp256k1_point_affine_linked_images.py", "check_arm64_artifacts.py",
                "check_secp256k1_point_affine_callers.py", "test_secp256k1_point_affine_callers.py",
                "check_secp256k1_point_affine_native.sh", "check_secp256k1_point_affine_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "check_p256_point_affine_linked_images.py", "check_bls_fp2_mul_nr_linked_images.py",
                "check_bls_fp6_neg_linked_images.py", "check_bls_fp_sub_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if isinstance(proof, P256FieldProof):
            op = proof.name.rsplit("-", 1)[1].title()
            extra.update(root / "tests/runner" / name for name in (
                f"lean/ExpectedP256Mod{op}.lean", "check_modular_add_linked_images.py",
                "lean/P256ModPowRecords.lean", "check_p256_mod_pow_trace.py", "check_modular_pow_linked_images.py",
                "check_secp256k1_mod_pow_vectors.py", "p256_mod_pow_evidence.py"))
            _regular_sources(root, extra)
        if proof.name == "p256-mod-pow":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedP256ModPow.lean", "lean/CheckP256ModPow.lean", "lean/P256ModPowVectors.lean",
                "lean/P256ModPowRecords.lean", "check_p256_mod_pow_trace.py", "p256_mod_pow_evidence.py",
                "check_p256_mod_pow_supporting_proofs.sh", "check_modular_pow_linked_images.py",
                "check_arm64_artifacts.py", "check_modular_add_linked_images.py",
                "check_secp256k1_mod_pow_callers.py", "test_secp256k1_mod_pow_callers.py",
                "check_secp256k1_mod_pow_vectors.py", "check_bls_fp_neg_standard_vectors.py",
                "check_bls_fp2_mul_nr_linked_images.py", "check_bls_fp6_neg_linked_images.py",
                "check_bls_fp_sub_linked_images.py", "check_kzg_fr_mul_linked_images.py",
                "check_x86_sha256_artifacts.py", "check_x25519_add_linked_images.py",
                "check_x25519_invert_linked_images.py", "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-mod-pow":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1ModPow.lean", "lean/CheckSecp256k1ModPow.lean", "lean/P256ModPowVectors.lean",
                "check_p256_mod_pow_supporting_proofs.sh", "check_modular_pow_linked_images.py", "check_arm64_artifacts.py",
                "check_secp256k1_mod_pow_callers.py", "test_secp256k1_mod_pow_callers.py",
                "check_secp256k1_mod_pow_native.sh", "check_secp256k1_mod_pow_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-mod-mul":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1ModMul.lean", "lean/CheckSecp256k1ModMul.lean", "lean/P256ModMulVectors.lean",
                "check_p256_mod_mul_supporting_proofs.sh", "check_secp256k1_mod_mul_linked_images.py", "check_ed25519_scalar_mul_linked_images.py",
                "check_secp256k1_mod_mul_callers.py", "test_secp256k1_mod_mul_callers.py",
                "check_secp256k1_mod_mul_native.sh", "check_secp256k1_mod_mul_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "secp256k1-mod-sub":
            extra.update(root / "tests/runner" / name for name in (
                "lean/ExpectedSecp256k1ModSub.lean", "lean/CheckModularSub.lean", "lean/ModularSubVectors.lean",
                "check_modular_sub_supporting_proofs.sh", "check_modular_sub_linked_images.py",
                "check_secp256k1_mod_sub_callers.py", "test_secp256k1_mod_sub_callers.py",
                "check_secp256k1_mod_sub_native.sh", "check_secp256k1_mod_sub_vectors.py",
                "check_modular_add_linked_images.py", "generate_riscv64_sail_decode.py",
                "abi_arm64.s", "abi_x86_64.s", "abi_riscv64.s"))
            _regular_sources(root, extra)
        if proof.name == "kzg-cell-challenge":
            extra.update(root / path for path in (
                "include/kzg.inc", "tests/runner/check_kzg_cell_challenge_linked_images.py",
                "tests/runner/check_kzg_cell_challenge_profiles.py", "tests/runner/check_kzg_cell_challenge_native.sh",
                "tests/runner/kzg_cell_challenge_native.c", "tests/runner/check_kzg_cell_challenge_supporting_proofs.sh",
                "tests/runner/check_sha256_linked_images.py", "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                "tests/runner/check_kzg_fr_mul_linked_images.py", "tests/runner/generate_riscv64_sail_decode.py",
                "tests/runner/lean/ExpectedKzgCellChallenge.lean", "tests/runner/lean/CheckKzgCellChallenge.lean",
                "tests/runner/lean/KzgCellChallengeVectors.lean", "tests/runner/kzg_challenge_replay.py",
            ))
            extra.update(root / "tests/runner" / f"abi_{isa}.s" for isa in ("arm64", "riscv64", "x86_64"))
            _regular_sources(root, extra)
        if proof.name == "kzg-challenge":
            extra.update(root / path for path in (
                "include/kzg.inc", "tests/runner/check_kzg_challenge_linked_images.py",
                "tests/runner/check_kzg_challenge_profiles.py", "tests/runner/check_kzg_challenge_native.sh",
                "tests/runner/kzg_challenge_native.c", "tests/generator/kzg_challenge_native_vectors.py",
                "tests/runner/check_sha256_linked_images.py", "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                "tests/runner/check_kzg_fr_mul_linked_images.py", "tests/runner/generate_riscv64_sail_decode.py",
                "tests/runner/lean/ExpectedKzgChallenge.lean", "tests/runner/lean/CheckKzgChallenge.lean",
                "tests/runner/lean/KzgChallengeVectors.lean", "tests/runner/kzg_challenge_replay.py",
            ))
            extra.update(root / "tests/runner" / f"abi_{isa}.s" for isa in ("arm64", "riscv64", "x86_64"))
            _regular_sources(root, extra)
        if proof.name in {"chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-init", "poly1305-emit", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
            extra = {root / "tests/runner" / f"abi_{isa}.s" for isa in ("arm64", "riscv64", "x86_64")}
            if proof.name == "chacha20-aead-encrypt":
                extra.update(root / path for path in (
                    "tests/generator/chacha20_aead_encrypt.py",
                    "tests/generator/chacha20_xor.py",
                    "tests/generator/chacha20_block.py",
                    "tests/generator/poly1305_mac.py",
                    "include/chacha20.inc",
                    "tests/runner/check_chacha20_xor_linked_images.py",
                    "tests/runner/check_poly1305_mac_linked_images.py",
                    "tests/runner/check_chacha20_block_linked_images.py",
                    "tests/runner/chacha20_aead_encrypt_abi.c",
                    "tests/runner/check_chacha20_aead_encrypt_vectors.py",
                    "tests/runner/test_chacha20_aead_encrypt_linked_images.py",
                    "tests/runner/check_chacha20_aead_encrypt_linked_images.py",
                    "tests/runner/check_chacha20_aead_encrypt_native.sh",
                    "tests/runner/check_chacha20_aead_encrypt_supporting_proofs.sh",
                    "tests/runner/chacha20_aead_encrypt_evidence.py",
                ))
            if proof.name == "chacha20-aead-decrypt":
                extra.update(root / path for path in (
                    "tests/generator/chacha20_aead_decrypt.py",
                    "tests/runner/check_chacha20_aead_encrypt_linked_images.py",
                    "tests/generator/chacha20_xor.py",
                    "tests/generator/chacha20_block.py",
                    "tests/generator/poly1305_mac.py",
                    "include/chacha20.inc",
                    "tests/runner/check_chacha20_xor_linked_images.py",
                    "tests/runner/check_poly1305_mac_linked_images.py",
                    "tests/runner/check_chacha20_block_linked_images.py",
                    "tests/runner/chacha20_aead_decrypt_abi.c",
                    "tests/runner/check_chacha20_aead_decrypt_vectors.py",
                    "tests/runner/test_chacha20_aead_decrypt_linked_images.py",
                    "tests/runner/check_chacha20_aead_decrypt_linked_images.py",
                    "tests/runner/check_chacha20_aead_decrypt_native.sh",
                    "tests/runner/check_chacha20_aead_decrypt_supporting_proofs.sh",
                    "tests/runner/chacha20_aead_decrypt_evidence.py",
                ))
            if proof.name == "chacha20-xor":
                extra.update(root / path for path in (
                    "tests/generator/chacha20_xor.py",
                    "tests/runner/chacha20_xor_abi.c",
                    "tests/runner/check_chacha20_xor_vectors.py",
                    "tests/runner/test_chacha20_xor_linked_images.py",
                    "tests/runner/check_chacha20_xor_linked_images.py",
                    "tests/runner/check_chacha20_xor_native.sh",
                    "tests/runner/check_chacha20_xor_supporting_proofs.sh",
                    "tests/runner/chacha20_xor_evidence.py",
                ))
            if proof.name == "bls-g2-compress":
                extra.update(root / path for path in (
                    "tests/generator/bls_g2_compress_vectors.py",
                    "tests/runner/test_bls_g2_compress_native.py",
                    "tests/runner/test_bls_g2_compress_linked_images.py",
                    "tests/runner/check_bls_g2_compress_linked_images.py",
                    "tests/runner/check_bls_g2_compress_native.sh",
                    "tests/runner/check_bls_g2_compress_supporting_proofs.sh",
                ))
            if proof.name == "bls-psi2":
                extra.update(root / path for path in (
                    "tests/generator/bls_psi2_vectors.py",
                    "tests/runner/test_bls_psi2_native.py",
                    "tests/runner/test_bls_psi2_linked_images.py",
                    "tests/runner/test_bls_psi2_registration.py",
                    "tests/runner/check_bls_psi2_linked_images.py",
                    "tests/runner/check_bls_psi2_native.sh",
                    "tests/runner/check_bls_psi2_supporting_proofs.sh",
                    "tests/runner/check_bls_g2_affine_linked_images.py",
                    "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                    "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                    "tests/runner/lean/ExpectedBlsPsi2Standard.lean",
                    "tests/runner/lean/ReplayEqual.lean",
                    "platform/build-all.sh",
                    "platform/check.py",
                    "platform/linux/Dockerfile",
                ))
                extra.update(
                    root / "platform" / system / name
                    for system in ("linux", "macos", "windows")
                    for name in ("build.sh", "platform.inc")
                )
                extra.add(root / "platform/macos/link-runner.sh")
            if proof.name == "bls-psi":
                extra.update(root / path for path in (
                    "tests/generator/bls_psi_vectors.py",
                    "tests/generator/bls_g2_affine_vectors.py",
                    "tests/runner/test_bls_psi_native.py",
                    "tests/runner/test_bls_psi_linked_images.py",
                    "tests/runner/test_bls_psi_registration.py",
                    "tests/runner/check_bls_psi_linked_images.py",
                    "tests/runner/check_bls_psi_native.sh",
                    "tests/runner/check_bls_psi_supporting_proofs.sh",
                    "tests/runner/check_bls_g2_affine_linked_images.py",
                    "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                    "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                    "tests/runner/lean/ExpectedBlsPsiStandard.lean",
                    "tests/runner/lean/ReplayEqual.lean",
                    "platform/build-all.sh",
                    "platform/check.py",
                    "platform/linux/Dockerfile",
                ))
                extra.update(
                    root / "platform" / system / name
                    for system in ("linux", "macos", "windows")
                    for name in ("build.sh", "platform.inc")
                )
                extra.add(root / "platform/macos/link-runner.sh")
            if proof is BLS_G2_DECODE:
                extra.update(root / path for path in (
                    "tests/runner/check_bls_g2_uncompress_linked_images.py",
                    "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                    "tests/runner/test_bls_g2_uncompress_native.py",
                ))
            if proof is BLS_G2_UNCOMPRESS or proof is BLS_G2_DECODE:
                extra.update(root / path for path in (
                    "tests/generator/bls_g2_affine_vectors.py",
                    "tests/generator/bls_g2_compress_vectors.py",
                    "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                    "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                    "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                    "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                    "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                    "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                ))
            if proof is BLS_G2_IN_SUBGROUP or proof is BLS_G2_DECODE:
                extra.update(root / path for path in (
                    "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                    "tests/runner/check_bls_psi_linked_images.py",
                    "tests/runner/check_bls_psi2_linked_images.py",
                    "tests/runner/generate_bls_g2_in_subgroup_sail.py",
                    "tests/generator/bls_clear_cofactor_vectors.py",
                    "tests/generator/bls_psi_vectors.py",
                    "tests/generator/bls_psi2_vectors.py",
                    "tests/generator/bls_g2_mul_vectors.py",
                ))
            if proof is BLS_CLEAR_COFACTOR:
                extra.update(root / path for path in (
                    "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                    "tests/runner/check_bls_psi_linked_images.py",
                    "tests/runner/check_bls_psi2_linked_images.py",
                    "tests/runner/generate_bls_clear_cofactor_sail.py",
                ))
            if proof is BLS_G2_MUL_NEG_X or proof is BLS_CLEAR_COFACTOR or proof is BLS_G2_IN_SUBGROUP or proof is BLS_G2_DECODE:
                extra.update(root / path for path in (
                    "tests/runner/check_bls_g2_mul_linked_images.py",
                    "tests/runner/check_bls_g2_neg_linked_images.py",
                    "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                    "tests/runner/check_p256_point_affine_linked_images.py",
                    "tests/runner/generate_bls_g2_mul_neg_x_sail.py",
                ))
            if proof is BLS_G2_MUL or proof is BLS_G2_MUL_NEG_X or proof is BLS_CLEAR_COFACTOR or proof is BLS_G2_IN_SUBGROUP or proof is BLS_G2_DECODE:
                extra.update(root / path for path in (
                    "tests/runner/check_bls_g2_add_linked_images.py",
                    "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                    "tests/runner/check_bls_fp6_neg_linked_images.py",
                    "tests/runner/generate_bls_g2_mul_sail.py",
                    "tests/runner/generate_riscv64_sail_decode.py",
                    "tests/generator/bls_g2_affine_vectors.py",
                    "tests/generator/bls_g2_double_vectors.py",
                    "tests/generator/bls_g2_add_vectors.py",
                ))
            if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
                stem = proof.name.replace("-", "_")
                shared = "bls_miller" if proof in (BLS_MILLER_ADD, BLS_MILLER_DOUBLE) else stem
                if shared == "bls_miller":
                    extra.update(root / path for path in (
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                if proof in (BLS_XMD, BLS_EXPAND_MESSAGE_XMD):
                    shared = "bls_xmd"
                    extra.update(root / path for path in (
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_FAST_VERIFY:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is KZG_VERIFY_BLOB_KZG_PROOF:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_fast_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_from_u64_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_kzg_roots_of_unity_linked_images.py",
                        "tests/runner/check_kzg_verify_impl_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_g2_uncompress_native.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is KZG_VERIFY_KZG_PROOF:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_fast_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_kzg_verify_impl_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_g2_uncompress_native.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is KZG_VERIFY_IMPL:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_g2_uncompress_native.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is KZG_TRUSTED_SETUP_OF_BYTES:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_fast_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g1_uncompress_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_g2_uncompress_native.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_ETH_FAST_AGGREGATE_VERIFY:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_fast_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_FAST_AGGREGATE_VERIFY_CACHED:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_point_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fast_aggregate_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_FAST_AGGREGATE_VERIFY:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_keys_linked_images.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_fast_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_affine_linked_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_core_verify_native.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_VERIFY:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_core_verify_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_CORE_VERIFY:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_key_validate_point_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_CORE_VERIFY_POINT:
                    extra.update(root / path for path in (
                        "tests/generator/bls_clear_cofactor_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_in_subgroup_vectors.py",
                        "tests/generator/bls_g2_mul_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/generator/bls_psi2_vectors.py",
                        "tests/generator/bls_psi_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_aggregate_linked_images.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g1_neg_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_in_subgroup_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_pairing_check_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_sign_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_sign_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_PAIRING_CHECK:
                    extra.update(root / path for path in (
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_pairing_check_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_final_exponentiation_linked_images.py",
                        "tests/runner/check_bls_fp12_conjugate_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_frobenius_linked_images.py",
                        "tests/runner/check_bls_fp12_inverse_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_inverse_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_miller_loop_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_bit_reversal_linked_images.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_kzg_fr_pow_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_MILLER_LOOP:
                    extra.update(root / path for path in (
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_miller_loop_vectors.py",
                        "tests/generator/bls_miller_vectors.py",
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_fp12_mul_line_standard_linked_images.py",
                        "tests/runner/check_bls_fp12_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_mul_v_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp6_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_miller_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_SIGN:
                    extra.update(root / path for path in (
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g1_add_linked_images.py",
                        "tests/runner/check_bls_g1_add_select_images.py",
                        "tests/runner/check_bls_g1_add_standard_images.py",
                        "tests/runner/check_bls_g1_affine_linked_images.py",
                        "tests/runner/check_bls_g1_compress_linked_images.py",
                        "tests/runner/check_bls_g1_double_linked_images.py",
                        "tests/runner/check_bls_g1_double_standard_images.py",
                        "tests/runner/check_bls_g1_mul_standard_profiles.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_secret_key_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_sk_to_pk_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_HASH_TO_G2:
                    extra.update(root / path for path in (
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_hash_to_g2_point_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_hash_to_g2_point_native.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_HASH_TO_G2_POINT:
                    extra.update(root / path for path in (
                        "tests/runner/check_aes128_ctr_linked_images.py",
                        "tests/runner/check_arm64_artifacts.py",
                        "tests/runner/check_bls_clear_cofactor_linked_images.py",
                        "tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py",
                        "tests/runner/check_bls_fp2_add_linked_images.py",
                        "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_square_linked_images.py",
                        "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_linked_images.py",
                        "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                        "tests/runner/check_bls_fp6_neg_linked_images.py",
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_fp_add_standard_linked_images.py",
                        "tests/runner/check_bls_fp_canonical_standard_images.py",
                        "tests/runner/check_bls_fp_from_bytes64_linked_images.py",
                        "tests/runner/check_bls_fp_from_bytes_standard_images.py",
                        "tests/runner/check_bls_fp_inverse_linked_images.py",
                        "tests/runner/check_bls_fp_inverse_standard_linked_images.py",
                        "tests/runner/check_bls_fp_mul_linked_images.py",
                        "tests/runner/check_bls_fp_mul_standard_images.py",
                        "tests/runner/check_bls_fp_neg_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp_pow_linked_images.py",
                        "tests/runner/check_bls_fp_pow_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp_sqrt_standard_linked_images.py",
                        "tests/runner/check_bls_fp_sub_linked_images.py",
                        "tests/runner/check_bls_fp_sub_standard_linked_images.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_g2_double_linked_images.py",
                        "tests/runner/check_bls_g2_mul_linked_images.py",
                        "tests/runner/check_bls_g2_mul_neg_x_linked_images.py",
                        "tests/runner/check_bls_g2_neg_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_iso_map_g2_linked_images.py",
                        "tests/runner/check_bls_psi2_linked_images.py",
                        "tests/runner/check_bls_psi_linked_images.py",
                        "tests/runner/check_bls_simple_swu_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_xmd_linked_images.py",
                        "tests/runner/check_curve25519_sub_linked_images.py",
                        "tests/runner/check_hmac_key_linked_images.py",
                        "tests/runner/check_hmac_linked_images.py",
                        "tests/runner/check_keccak_linked_images.py",
                        "tests/runner/check_kzg_challenge_profiles.py",
                        "tests/runner/check_kzg_fr_from_digest_linked_images.py",
                        "tests/runner/check_kzg_fr_inverse_linked_images.py",
                        "tests/runner/check_kzg_fr_mul_linked_images.py",
                        "tests/runner/check_modular_add_linked_images.py",
                        "tests/runner/check_p256_point_affine_linked_images.py",
                        "tests/runner/check_p256_point_load_linked_images.py",
                        "tests/runner/check_riscv64_sha256_artifacts.py",
                        "tests/runner/check_secp256k1_mod_add_callers.py",
                        "tests/runner/check_secp256k1_mod_mul_callers.py",
                        "tests/runner/check_secp256k1_mod_sub_callers.py",
                        "tests/runner/check_sha256_linked_images.py",
                        "tests/runner/check_x25519_add_linked_images.py",
                        "tests/runner/check_x25519_invert_linked_images.py",
                        "tests/runner/check_x86_sha256_artifacts.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_simple_swu_native.py",
                        "tests/runner/test_bls_xmd_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_SIMPLE_SWU:
                    extra.update(root / path for path in (
                        "tests/runner/check_bls_fp_add_linked_images.py",
                        "tests/runner/check_bls_swu_g_linked_images.py",
                        "tests/runner/check_bls_fp2_inverse_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_fp2_neg_standard_linked_images.py",
                        "tests/runner/check_bls_fp2_sgn0_linked_images.py",
                        "tests/runner/check_bls_fp2_sqrt_linked_images.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is BLS_AGGREGATE:
                    extra.update(root / path for path in (
                        "tests/generator/bls_g2_affine_vectors.py",
                        "tests/generator/bls_g2_double_vectors.py",
                        "tests/generator/bls_g2_add_vectors.py",
                        "tests/generator/bls_g2_compress_vectors.py",
                        "tests/runner/check_bls_g2_add_linked_images.py",
                        "tests/runner/check_bls_g2_compress_linked_images.py",
                        "tests/runner/check_bls_g2_uncompress_linked_images.py",
                        "tests/runner/check_bls_g2_affine_linked_images.py",
                        "tests/runner/check_bls_fp_to_bytes_standard_images.py",
                        "tests/runner/check_bls_fp2_sign_bit_standard_images.py",
                        "tests/runner/check_bls_fp_neg_standard_vectors.py",
                        "tests/runner/check_bls_fp2_mul_nr_linked_images.py",
                        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
                        "tests/runner/test_bls_g2_uncompress_native.py",
                        "tests/runner/generate_riscv64_sail_decode.py",
                        "tests/runner/abi_arm64.s", "tests/runner/abi_x86_64.s", "tests/runner/abi_riscv64.s",
                    ))
                elif proof is not BLS_G2_UNCOMPRESS and proof is not BLS_G2_DECODE:
                    extra.add(root / f"tests/generator/{shared}_vectors.py")
                extra.add(root / "tests/runner/lean" / (f"Expected{proof.namespace}.lean" if proof is BLS_G2_UNCOMPRESS or proof is BLS_G2_DECODE else
                                                         f"Expected{proof.namespace.replace('.', '')}Standard.lean"))
                extra.update(root / path for path in (
                    "tests/runner/test_bls_g2_uncompress_native.py" if proof is BLS_G2_DECODE else
                    f"tests/runner/test_{shared}_native.py",
                    f"tests/runner/test_{shared}_linked_images.py",
                    f"tests/runner/test_{shared}_registration.py",
                    f"tests/runner/check_{shared}_linked_images.py",
                    f"tests/runner/check_{stem}_native.sh",
                    f"tests/runner/check_{stem}_supporting_proofs.sh",
                    "tests/runner/check_bls_fp2_add_standard_linked_images.py",
                    "tests/runner/check_bls_fp2_sub_standard_linked_images.py",
                    "tests/runner/check_bls_fp2_square_standard_linked_images.py",
                    "tests/runner/check_bls_fp_mul_linked_images.py",
                    "tests/runner/check_bls_fp_pow_linked_images.py",
                    "tests/runner/check_bls_fp6_neg_linked_images.py",
                    "tests/runner/check_bls_fp_sub_linked_images.py",
                    "tests/runner/check_bls_psi_linked_images.py",
                    "tests/runner/check_kzg_fr_inverse_linked_images.py",
                    "tests/runner/check_bls_fp_neg_standard_vectors.py",
                    "tests/runner/check_bls_fp2_mul_standard_linked_images.py",
                    "tests/runner/check_bls_g2_double_linked_images.py",
                    "tests/runner/check_p256_point_affine_linked_images.py",
                    "tests/runner/check_x25519_add_linked_images.py",
                    "tests/runner/replay_audited_proofs.py",
                    "tests/runner/lean/ReplayEqual.lean",
                    "platform/build-all.sh",
                    "platform/check.py",
                    "platform/linux/Dockerfile",
                ))
                extra.update(
                    root / "platform" / system / name
                    for system in ("linux", "macos", "windows")
                    for name in ("build.sh", "platform.inc")
                )
                extra.add(root / "platform/macos/link-runner.sh")
            _regular_sources(root, extra)
        return (self._shared | {path.relative_to(root).as_posix(): source_digest(root, path, proof)
                                for path in documents | extra})


def source_hashes(root, proof=HMAC):
    return ProofSources(root).hashes(proof)


def raw_json(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def replay_keys(root, proof, build=None):
    build = root / "build" if build is None else build
    documentation = root / proof.documentation
    text = documentation.read_text(encoding="utf-8")
    return replay_evidence.keys(
        root, build, proof.name, expected_statement(proof), source_digest(root, documentation, proof), proof.claims,
        replay_evidence.requirement_sections(text, proof.functions),
        replay_evidence.requirement_sections(text, proof.functions, include_unrelated_contents=False),
    )


def validate_bit_reversal_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_bit_reversal`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one KZG bit reversal contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for name in ("Caller must", "Function does", "Function never", "Proofs"):
        if section.count(f"### {name}\n") != 1:
            raise ValueError(f"KZG bit reversal is missing the {name} section")
    abi = section.split("### ABI\n", 1)[-1].split("\n### ", 1)[0].strip().splitlines()
    if abi != [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_bit_reversal`, local to the BLS12-381 object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `array`, `n`, `size`.",
    ] or "crypto_kzg_bit_reversal(array, n, size) -> status" not in section:
        raise ValueError("KZG bit reversal ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_bit_reversal_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgBitReversal.lean":
        raise ValueError("KZG bit reversal proof scope differs")


def validate_domain_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_domain`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one KZG domain contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for name in ("Caller must", "Function does", "Function never", "Proofs"):
        if section.count(f"### {name}\n") != 1:
            raise ValueError(f"KZG domain is missing the {name} section")
    abi = section.split("### ABI\n", 1)[-1].split("\n### ", 1)[0].strip().splitlines()
    if abi != [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_domain`, local to the BLS12-381 object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `domain`.",
    ] or "crypto_kzg_domain(domain) -> status" not in section:
        raise ValueError("KZG domain ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_domain_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgDomain.lean":
        raise ValueError("KZG domain proof scope differs")


def validate_canonical_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_canonical`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one canonicalization contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[-1].strip().splitlines()
    required = [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_fr_canonical`.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `a`, `result`.",
    ]
    if abi != required or "crypto_kzg_fr_canonical(a, result) -> status" not in section:
        raise ValueError("canonicalization ABI documentation differs")
    if any(section.count(f"### {heading}\n") != 1 for heading in
           ("Caller must", "Function does", "Function never", "Proofs")):
        raise ValueError("incomplete canonicalization requirements")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_canonical_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrCanonical.lean":
        raise ValueError("canonicalization proof scope differs")


def validate_fr_serializer_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_to_bytes`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr serialization contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[-1].strip().splitlines()
    required = [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_fr_to_bytes`, local to its object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `a`, `bytes`.",
    ]
    if abi != required or "crypto_kzg_fr_to_bytes(a, bytes) -> status" not in section:
        raise ValueError("Fr serialization ABI documentation differs")
    if any(section.count(f"### {heading}\n") != 1 for heading in
           ("Caller must", "Function does", "Function never", "Proofs")):
        raise ValueError("incomplete Fr serialization requirements")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_to_bytes_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrToBytes.lean":
        raise ValueError("Fr serialization proof scope differs")


def validate_fr_parser_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_from_bytes`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr parsing contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[-1].strip().splitlines()
    required = [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_fr_from_bytes`, local to its object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `bytes`, `result`.",
    ]
    if abi != required or "crypto_kzg_fr_from_bytes(bytes, result) -> status" not in section:
        raise ValueError("Fr parsing ABI documentation differs")
    if any(section.count(f"### {heading}\n") != 1 for heading in
           ("Caller must", "Function does", "Function never", "Proofs")):
        raise ValueError("incomplete Fr parsing requirements")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_from_bytes_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrFromBytes.lean":
        raise ValueError("Fr parsing proof scope differs")


def validate_fr_u64_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_from_u64`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr u64 encoding contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[-1].strip().splitlines()
    required = [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_fr_from_u64`, local to its object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `value`, `result`.",
    ]
    if abi != required or "crypto_kzg_fr_from_u64(value, result) -> status" not in section:
        raise ValueError("Fr u64 encoding ABI documentation differs")
    if any(section.count(f"### {heading}\n") != 1 for heading in
           ("Caller must", "Function does", "Function never", "Proofs")):
        raise ValueError("incomplete Fr u64 encoding requirements")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_from_u64_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrFromU64.lean":
        raise ValueError("Fr u64 encoding proof scope differs")


def validate_fr_digest_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_from_digest`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr digest contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[-1].strip().splitlines()
    required = [
        "- Role: L0.",
        "- Symbol: `crypto_kzg_fr_from_digest`, local to its object.",
        "- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).",
        "- Argument order: `digest`, `result`.",
    ]
    if abi != required or "crypto_kzg_fr_from_digest(digest, result) -> status" not in section:
        raise ValueError("Fr digest ABI documentation differs")
    if any(section.count(f"### {heading}\n") != 1 for heading in
           ("Caller must", "Function does", "Function never", "Proofs")):
        raise ValueError("incomplete Fr digest requirements")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_from_digest_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrFromDigest.lean":
        raise ValueError("Fr digest proof scope differs")


def validate_ed25519_expand_requirements(root, proof):
    path = root / proof.documentation
    doc = path.read_text(encoding="utf-8")
    title = "## Function `crypto_ed25519_expand`\n"
    if doc.count(title) != 1:
        raise ValueError("expected one Ed25519 Expand contract")
    section = doc.split(title, 1)[1].split("\n## ", 1)[0]
    abi = section.split("### ABI\n", 1)[1].split("\n### ", 1)[0].splitlines()
    if "- Role: L0." not in abi or "- Symbol: `crypto_ed25519_expand`." not in abi:
        raise ValueError("Ed25519 Expand ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_expand_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedEd25519Expand.lean":
        raise ValueError("Ed25519 Expand proof scope differs")
    if scope["targets"]["linux-riscv64"].get("compressed_return_fetch_suffix_hex") != "1300":
        raise ValueError("Ed25519 Expand RV64 return fetch parcel differs")
    from check_ed25519_expand_linked_images import SHA_CALL_DELTAS
    for target, binding in scope["targets"].items():
        if target.startswith("windows-"):
            isa = target.removeprefix("windows-").removesuffix("-sha")
            profile = "windows-sha" if target.endswith("-sha") else "windows"
            if binding.get("sha512_call_delta") != SHA_CALL_DELTAS[(isa, profile)]:
                raise ValueError(f"{target}: Ed25519 Expand SHA-512 call delta differs")


def validate_fr_pow_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_pow`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr power contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for required in ("crypto_kzg_fr_pow(base, exponent, result) -> status", "- Role: L0.",
                     "- Symbol: `crypto_kzg_fr_pow`.", "- Argument order: `base`, `exponent`, `result`."):
        if section.count(required) != 1:
            raise ValueError("Fr power ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_pow_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrPow.lean":
        raise ValueError("Fr power proof scope differs")


def validate_fr_inverse_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_fr_inverse`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Fr inverse contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for required in ("crypto_kzg_fr_inverse(a, result) -> status", "- Role: L0.",
                     "- Symbol: `crypto_kzg_fr_inverse`, local to its object.",
                     "- Argument order: `a`, `result`.",
                     "### Arguments\n", "### Returns\n", "### Caller must\n", "### Function does\n",
                     "### Function never\n", "### Effects\n", "### Reference\n", "### Proofs\n"):
        if section.count(required) != 1:
            raise ValueError("Fr inverse ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fr_inverse_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFrInverse.lean":
        raise ValueError("Fr inverse proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["commit"]) != ("EthLib.Cryptography.Bls.Fr.inverse",
                                         "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("Fr inverse reference differs")


def validate_roots_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_kzg_roots_of_unity`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one KZG roots of unity contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for required in ("crypto_kzg_roots_of_unity(order, roots) -> status", "- Role: L0.",
                     "- Symbol: `crypto_kzg_roots_of_unity`, local to its object.",
                     "- Argument order: `order`, `roots`.",
                     "### Arguments\n", "### Returns\n", "### Caller must\n", "### Function does\n",
                     "### Function never\n", "### Effects\n", "### Confidentiality\n", "### Limits\n",
                     "### ABI\n", "### Reference\n", "### Proofs\n"):
        if section.count(required) != 1:
            raise ValueError("KZG roots of unity ABI documentation differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_roots_of_unity_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgRootsOfUnity.lean":
        raise ValueError("KZG roots of unity proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["commit"]) != ("EthLib.Cryptography.Kzg.computeRootsOfUnity",
                                         "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG roots of unity reference differs")


def validate_ed25519_public_key_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_public_key_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedEd25519PublicKey.lean":
        raise ValueError("Ed25519 PublicKey registered scope differs")
    for target, binding in scope["targets"].items():
        symbol, = binding["entries"]
        claim = binding["theorems"][symbol]
        arch = claim.split(".")[3]
        unit = "X86" if arch == "X86_64" else arch
        if binding["statement_modules"][symbol] != f"lean/Proofs/Ed25519PublicKey/{unit}QualifiedEqual.lean":
            raise ValueError(f"{target}: Ed25519 PublicKey equality module differs")
        if binding.get("link_profile") != ("windowsSha" if target.startswith("windows-") and target.endswith("-sha")
                                          else "windowsBaseline" if target.startswith("windows-")
                                          else None if target == "linux-riscv64" else "unix"):
            raise ValueError(f"{target}: Ed25519 PublicKey link profile differs")
    if scope["targets"]["linux-riscv64"].get("compressed_return_fetch_suffix_hex") != "0100":
        raise ValueError("Ed25519 PublicKey RISC-V fetch continuation differs")
    ref = scope["reference"]
    if (ref["entry"], ref["ethereum_ethlib_commit"], ref["upstream"], ref["ethlib_commit"]) != (
            "Crypto.Ed25519.PublicKey.rfcPublicKey", "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
            "EthLib.Cryptography.Hash.Sha512.hash64", "24168b5eb7ed5064adc2e5b028c88eab796b14fe"):
        raise ValueError("Ed25519 PublicKey reference binding differs")


def ed25519_public_key_bridge_checks(root):
    from ed25519_public_key_evidence import BRIDGE, COUNTS, FPCR, PROFILES, SAIL, STACK
    scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_public_key_equal"]
    return {"rfc8032": scope["reference"], "rfc8032_axiom_audit": list(BRIDGE),
            "rfc8032_kernel_replay": "fresh kernel; successful exit", "arm64_fpcr_audit": FPCR,
            "riscv64_sail_audit": SAIL, "native_linux_profiles": list(PROFILES), "native_direct_seeds": 1285,
            "production_vector_counts": COUNTS, "native_stack_bytes": dict(zip(PROFILES, STACK))}


def ed25519_hash_bridge_checks(root):
    from ed25519_hash_evidence import BRIDGE, DIRECT_CASES, FPCR, PRODUCTION, PROFILES, SAIL, STACK
    scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_hash_equal"]
    return {"rfc8032": scope["reference"], "rfc8032_axiom_audit": list(BRIDGE),
            "rfc8032_kernel_replay": "fresh kernel; successful exit", "arm64_fpcr_audit": FPCR,
            "riscv64_sail_audit": SAIL, "native_linux_profiles": list(PROFILES), "native_direct_cases": DIRECT_CASES,
            "production_vector_counts": PRODUCTION, "native_stack_bytes": dict(zip(PROFILES, STACK))}


def validate_ed25519_hash_requirements(root, proof):
    doc = (root / proof.documentation).read_text(encoding="utf-8")
    heading = "## Function `crypto_ed25519_hash`\n"
    if doc.count(heading) != 1:
        raise ValueError("expected one Ed25519 hash contract")
    section = doc.split(heading, 1)[1].split("\n## ", 1)[0]
    for text in ("crypto_ed25519_hash(prefix, prefix_length, message, digest) -> status",
                 "### Caller must\n", "### Function does\n", "### Function never\n",
                 "- Role: L0.", "- Symbol: `crypto_ed25519_hash`, local to its object."):
        if section.count(text) != 1:
            raise ValueError("Ed25519 hash contract differs")
    scope = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_hash_equal"]
    claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
              for target, binding in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedEd25519Hash.lean":
        raise ValueError("Ed25519 hash proof scope differs")
    for target, binding in scope["targets"].items():
        if target == "linux-riscv64":
            if binding.get("compressed_return_fetch_suffix_hex") != "1300":
                raise ValueError("Ed25519 hash RV64 return fetch parcel differs")
        else:
            linked = ("windowsSha" if target.endswith("-sha") else "windowsBaseline") if target.startswith("windows-") else "unix"
            if binding.get("link_profile") != linked:
                raise ValueError(f"{target}: Ed25519 hash link profile differs")
    ref = scope["reference"]
    if (ref["entry"], ref["ethereum_ethlib_commit"], ref["upstream"], ref["ethlib_commit"], ref["rfc_text_sha256"]) != (
            "Crypto.Reference.Ed25519HashRFC.reference", "784bccaf1632af158cbe8fd7c056137cfd6c47b8",
            "EthLib.Cryptography.Hash.Sha512.hash64", "24168b5eb7ed5064adc2e5b028c88eab796b14fe",
            "ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3"):
        raise ValueError("Ed25519 hash reference binding differs")


def validate_kzg_blob_to_poly_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_blob_to_poly_equal"]
    claims = {target: {"profile": entry["abi"], "theorems": entry["theorems"]}
              for target, entry in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgBlobToPoly.lean":
        raise ValueError("KZG blob parser scope differs")
    for entry in scope["targets"].values():
        symbol, = entry["entries"]
        arch = entry["theorems"][symbol].split(".")[3]
        unit = {"ARM64": "ARM", "X86_64": "X86", "RISCV64": "RISCV"}[arch]
        if entry["statement_modules"] != {symbol: f"lean/Proofs/KzgBlobToPoly/{unit}Equal.lean"}:
            raise ValueError("KZG blob parser statement module differs")
    rv = scope["targets"]["linux-riscv64"]
    if (rv["object_return_fetch_suffix_hex"], rv["compressed_return_fetch_suffix_hex"]) != ("0100", "1300"):
        raise ValueError("KZG blob parser return fetch suffix differs")
    ref = scope["reference"]
    if (ref["entry"], ref["commit"]) != (
            "EthLib.Cryptography.Kzg.bytesToBlsFields", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG blob parser upstream reference differs")


def blob_to_poly_test_evidence(output):
    native = (output / "kzg-blob-to-poly-native.log").read_text().splitlines()
    direct = "PASS 17 direct KZG blob parser vectors, guards, and ABI"
    profiles = {"linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64"}
    starts = [line for line in native if line.startswith("linux-")]
    if len(starts) != len(profiles) or set(starts) != profiles or native.count(direct) != len(profiles):
        raise ValueError("KZG blob parser native profile evidence differs")
    for profile in profiles:
        start = native.index(profile)
        finish = next((i for i in range(start + 1, len(native)) if native[i] in profiles), len(native))
        group = native[start + 1:finish]
        if not group or group[0] != direct or any("FAIL" in line for line in group):
            raise ValueError(f"missing {profile} blob parser guard and production evidence")
        for vector in ("kzg-generated.bin", "kzg-official.bin"):
            if not any(line.startswith(f"PASS {vector}: ") for line in group):
                raise ValueError(f"missing {profile} production vectors from {vector}")
    expected = {f"PASS rejected {isa} {kind} mutation" for isa in ("arm64", "x86_64", "riscv64")
                for kind in ("count-load", "parser-call")}
    expected.add("PASS rejected riscv64 compressed-return fetch mutation")
    mutations = (output / "kzg-blob-to-poly-mutations.log").read_text().splitlines()
    if len(mutations) != len(expected) or set(mutations) != expected:
        raise ValueError("KZG blob parser linked mutation evidence differs")
    return {"native_profiles": sorted(profiles), "linked_mutations": sorted(expected)}


def validate_bls_fp6_mul_v_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp6_mul_v_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp6MulVStandard.lean":
        raise ValueError("BLS Fp6 multiplication by v proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Bls.Fp6.mulByV", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS Fp6 multiplication by v EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS Fp6 multiplication by v Sail fetch suffix differs")


def bls_fp6_mul_v_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-fp2-target", "wrong-fp2-argument", "wrong-return-fetch-suffix",
                 "wrong-square-result-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp6MulVStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp6_mul_v_test_evidence(output):
    stem = "bls-fp6-mul-v"
    checks = bls_fp6_mul_v_checks()
    for kind in ("statement", "vectors"):
        if (output / f"{stem}-{kind}.log").read_bytes():
            raise ValueError(f"BLS Fp6 multiplication by v {kind} log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    framing = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / f"{stem}-fpcr-kernel.log").read_text(), re.M)
    if framing != checks["arm64_fpcr_replayed"] or replayed != framing:
        raise ValueError("BLS Fp6 multiplication by v arbitrary FPCR replay differs")
    direct = [f"{profile}: 92 direct ABI vectors passed" for profile in checks["native_profiles"]]
    if (output / f"{stem}-direct.log").read_text().splitlines() != direct:
        raise ValueError("BLS Fp6 multiplication by v direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("BLS Fp6 multiplication by v production profiles differ")
    for index, heading in enumerate(headings):
        stop = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:stop]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases or
                "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases or
                any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"BLS Fp6 multiplication by v production evidence differs for {heading}")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("BLS Fp6 multiplication by v linked mutation evidence differs")
    return checks


def validate_bls_fp2_mul_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp2_mul_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp2MulStandard.lean":
        raise ValueError("BLS Fp2 multiplication proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["upstream_file"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Fp2.mul", "EthLib/Cryptography/Fp2.lean", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS Fp2 multiplication EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS Fp2 multiplication Sail fetch suffix differs")


def bls_fp2_mul_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-scalar-target", "wrong-modulus-literal", "wrong-return-fetch-suffix")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp2MulStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def validate_bls_fp2_square_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp2_square_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp2SquareStandard.lean":
        raise ValueError("BLS Fp2 squaring proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Bls.Fp2.mul", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS Fp2 squaring EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS Fp2 squaring Sail fetch suffix differs")


def bls_fp2_square_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-scalar-target", "wrong-direct-fp6-inverse-argument", "wrong-return-fetch-suffix",
                 "wrong-alias-caller-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp2SquareStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def validate_bls_fp2_inverse_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp2_inverse_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp2Inverse.lean":
        raise ValueError("BLS Fp2 inversion proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Fp2.inverse", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS Fp2 inversion EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS Fp2 inversion Sail fetch suffix differs")


def validate_p256_ecdh_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["p256_ecdh_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedP256ECDH.lean":
        raise ValueError("P-256 ECDH proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Secp256r1.Point.decodeUncompressed + Point.mul", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("P-256 ECDH EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("P-256 ECDH Sail fetch suffix differs")


def validate_p256_point_load_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["p256_point_load_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedP256PointLoad.lean":
        raise ValueError("P-256 point load proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Secp256r1.Point.decodeUncompressed", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("P-256 point load EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("P-256 point load Sail fetch suffix differs")


def validate_bls_fp2_sqrt_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp2_sqrt_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp2Sqrt.lean":
        raise ValueError("BLS Fp2 square root proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Fp2.sqrt", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS Fp2 square root EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS Fp2 square root Sail fetch suffix differs")


def validate_bls_g1_add_affine_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g1_add_affine_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG1AddAffine.lean":
        raise ValueError("BLS G1 affine addition proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.G1.add", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS G1 affine addition EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS G1 affine addition Sail fetch suffix differs")


def validate_bls_fp6_inverse_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp6_inverse_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp6Inverse.lean":
        raise ValueError("BLS degree-six field inversion proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp6.inverse", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-six field inversion EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS degree-six field inversion Sail fetch suffix differs")


def validate_bls_fp12_inverse_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_inverse_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12Inverse.lean":
        raise ValueError("BLS degree-twelve field inversion proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.inverse", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field inversion EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS degree-twelve field inversion Sail fetch suffix differs")


def validate_bls_fp12_mul_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_mul_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12MulStandard.lean":
        raise ValueError("BLS degree-twelve field multiplication proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.mul", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field multiplication EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS degree-twelve field multiplication Sail fetch suffix differs")


def validate_bls_fp12_cyclotomic_square_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_cyclotomic_square_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12CyclotomicSquareStandard.lean":
        raise ValueError("BLS degree-twelve field cyclotomic squaring proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.cyclotomicSquare", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field cyclotomic squaring EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("BLS degree-twelve field cyclotomic squaring Sail fetch suffix differs")


def validate_bls_fp12_mul_line_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_mul_line_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12MulLineStandard.lean":
        raise ValueError("BLS degree-twelve field sparse line multiplication proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.mul", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field sparse line multiplication EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS degree-twelve field sparse line multiplication Sail fetch suffix differs")


def validate_bls_final_exponentiation_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_final_exponentiation_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFinalExponentiation.lean":
        raise ValueError("BLS degree-twelve field final exponentiation proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.finalExponentiation", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field final exponentiation EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("BLS degree-twelve field final exponentiation Sail fetch suffix differs")


def validate_kzg_interpolate_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_interpolate_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgInterpolate.lean":
        raise ValueError("KZG interpolation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.Interpolate.reference", "EthLib.Cryptography.Kzg.interpolateCosetEvals",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG interpolation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (464, 876810) if "arm64" in target else
            (592, 1647960) if "riscv64" in target else
            (400, 1148107))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG interpolation bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "2d71":
        raise ValueError("KZG interpolation Sail fetch suffix differs")


def validate_kzg_compute_verify_cell_kzg_proof_batch_challenge_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_verify_cell_kzg_proof_batch_challenge_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeVerifyCellKzgProofBatchChallenge.lean":
        raise ValueError("KZG cell batch challenge proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.reference", "EthLib.Cryptography.Kzg.computeVerifyCellKzgProofBatchChallenge",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG cell batch challenge EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        isa = "ARM64" if "arm64" in target else "RISCV64" if "riscv64" in target else "X86_64"
        stack = {"ARM64": 2832, "RISCV64": 2992, "X86_64": 2656}[isa]
        steps = f"Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.{isa}.bound"
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG cell batch challenge bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG cell batch challenge Sail fetch suffix differs")


def validate_kzg_compute_challenge_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_challenge_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeChallenge.lean":
        raise ValueError("KZG compute challenge proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeChallenge.reference", "EthLib.Cryptography.Kzg.computeChallenge",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG compute challenge EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (2832, "17924253 + Crypto.Kzg.Challenge.ARM64.Accelerated.budget") if "arm64" in target else
            (2992, 35642574) if "riscv64" in target else
            (2640, 18647570 if target.endswith("-sha") else 22069700))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG compute challenge bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG compute challenge Sail fetch suffix differs")


def validate_kzg_compute_blob_kzg_proof_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_blob_kzg_proof_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeBlobKzgProof.lean":
        raise ValueError("KZG blob proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeBlobKzgProof.reference", "EthLib.Cryptography.Kzg.computeBlobKzgProof",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG blob proof EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (2832, "34579251768 + Crypto.Kzg.Challenge.ARM64.Accelerated.budget") if "arm64" in target else
            (2992, 74910858787) if "riscv64" in target else
            (2640, 61442026867 if target.endswith("-sha") else 61445448997))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG blob proof bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG blob proof Sail fetch suffix differs")


def validate_kzg_compute_kzg_proof_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_kzg_proof_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeKzgProof.lean":
        raise ValueError("KZG point proof proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeKzgProof.reference", "EthLib.Cryptography.Kzg.computeKzgProof",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG point proof EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (1712, 34562458940) if "arm64" in target else
            (1840, 74883606607) if "riscv64" in target else
            (1616, 61425477589))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG point proof bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG point proof Sail fetch suffix differs")


def validate_kzg_blob_to_kzg_commitment_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_blob_to_kzg_commitment_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgBlobToKzgCommitment.lean":
        raise ValueError("KZG blob commitment proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.BlobToKzgCommitment.reference", "EthLib.Cryptography.Kzg.blobToKzgCommitment",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG blob commitment EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (1616, 3705849710) if "arm64" in target else
            (1728, 7011819500) if "riscv64" in target else
            (1560, 8164870295))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG blob commitment bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG blob commitment Sail fetch suffix differs")


def validate_kzg_compute_cells_and_kzg_proofs_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_cells_and_kzg_proofs_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeCellsAndKzgProofs.lean":
        raise ValueError("KZG compute cells and KZG proofs proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeCellsAndKzgProofs.reference", "EthLib.Cryptography.Kzg.computeCellsAndKzgProofs",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG compute cells and KZG proofs EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (2560, 142341131812) if "arm64" in target else
            (2704, 269774903137) if "riscv64" in target else
            (2424, 314202468011))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG compute cells and KZG proofs bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("KZG compute cells and KZG proofs Sail fetch suffix differs")


def validate_kzg_compute_cells_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_compute_cells_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgComputeCells.lean":
        raise ValueError("KZG compute cells proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ComputeCells.reference", "EthLib.Cryptography.Kzg.computeCells",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG compute cells EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (576, 205674635) if "arm64" in target else
            (736, 386625967) if "riscv64" in target else
            (480, 259379004))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG compute cells bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG compute cells Sail fetch suffix differs")


def validate_kzg_extended_cells_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_extended_cells_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgExtendedCells.lean":
        raise ValueError("KZG extended cells proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ExtendedCells.reference", "EthLib.Cryptography.Kzg.cellsOfExtendedEvaluations",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG extended cells EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (464, 140106923) if "arm64" in target else
            (592, 259053598) if "riscv64" in target else
            (400, 176075193))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG extended cells bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("KZG extended cells Sail fetch suffix differs")


def validate_kzg_coset_fft_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_coset_fft_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgCosetFft.lean":
        raise ValueError("KZG coset FFT proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.CosetFft.reference", "EthLib.Cryptography.Kzg.cosetFftField",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG coset FFT EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (256, "28 + (459 * 2^k + 29) + (25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 367) + 16)") if "arm64" in target else
            (368, "44 + (882 * 2^k + 63) + (25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 661) + 16)") if "riscv64" in target else
            (280, "30 + (601 * 2^k + 32) + (25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 440) + 16)"))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG coset FFT bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG coset FFT Sail fetch suffix differs")


def validate_kzg_eval_to_coeff_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_eval_to_coeff_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgEvalToCoeff.lean":
        raise ValueError("KZG evaluation to coefficients proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.EvalToCoeff.reference", "EthLib.Cryptography.Kzg.polynomialEvalToCoeff",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG evaluation to coefficients EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (464, 64437107) if "arm64" in target else
            (592, 119183637) if "riscv64" in target else
            (400, 81206549))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG evaluation to coefficients bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG evaluation to coefficients Sail fetch suffix differs")


def validate_kzg_g1_lincomb_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_g1_lincomb_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgG1Lincomb.lean":
        raise ValueError("KZG G1 linear combination proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.G1Lincomb.reference", "EthLib.Cryptography.Kzg.g1LincombPoints",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG G1 linear combination EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (1520, "(1 + 33*n + 32*(n+776)) * (12471 + 256) + 1 + 48") if "arm64" in target else
            (1616, "(1 + 33*n + 32*(n+776)) * (23803 + 256) + 1 + 48") if "riscv64" in target else
            (1488, "(1 + 33*n + 32*(n+776)) * (27786 + 256) + 1 + 48"))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG G1 linear combination bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG G1 linear combination Sail fetch suffix differs")


def validate_kzg_g1_fft_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_g1_fft_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgG1Fft.lean":
        raise ValueError("KZG G1 FFT proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.G1Fft.reference", "EthLib.Cryptography.Kzg.fftG1",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG G1 FFT EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (2368, "(8 + 2^k * 66) + (k * (2^k/2 + 2) + 1) * (8 * 4173486) + 44") if "arm64" in target else
            (2480, "(2 + (9 + k*4 + 2^k * (12 + 7*k + 144))) + (k * (2^k/2 + 2) + 1) * (8 * 8075357) + 44") if "riscv64" in target else
            (2288, "(25 + 2^k * (17 + 8*k + 144)) + (k * (2^k/2 + 2) + 1) * (8 * 9403672) + 44"))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG G1 FFT bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "5971":
        raise ValueError("KZG G1 FFT Sail fetch suffix differs")


def validate_kzg_fft_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fft_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFft.lean":
        raise ValueError("KZG FFT proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.Fft.reference", "EthLib.Cryptography.Kzg.fftField",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG FFT EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = (
            (160, "25 + (8 + 2^k * 24) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 367) + 16") if "arm64" in target else
            (256, "25 + (2 + (9 + k*4 + 2^k * (12 + 7*k + 32))) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 661) + 16") if "riscv64" in target else
            (208, "25 + (25 + 2^k * (17 + 8*k + 32)) + 8 + (k * (2^k/2 + 2) + 1 + (1 + 2^k)) * (6 * 440) + 16"))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG FFT bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG FFT Sail fetch suffix differs")


def validate_kzg_fk20_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_fk20_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgFk20.lean":
        raise ValueError("KZG FK20 proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.Fk20.reference", "EthLib.Cryptography.Kzg.computeCellsAndKzgProofsPolynomialcoeff",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG FK20 EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = ((2464, 142275564100) if "arm64" in target else (2592, 269647330768)
                        if "riscv64" in target else (2352, 314119164200))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG FK20 bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG FK20 Sail fetch suffix differs")


def validate_kzg_proof_impl_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_proof_impl_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgProofImpl.lean":
        raise ValueError("KZG proof implementation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.ProofImpl.reference", "EthLib.Cryptography.Kzg.computeKzgProofImpl",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG proof implementation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = ((1616, 34561094806) if "arm64" in target else (1728, 74874711353)
                        if "riscv64" in target else (1552, 61422875729))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG proof implementation bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG proof implementation Sail fetch suffix differs")


def validate_kzg_evaluate_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_evaluate_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgEvaluate.lean":
        raise ValueError("KZG evaluation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.Evaluate.reference", "EthLib.Cryptography.Kzg.evaluatePolynomialInEvaluationForm",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG evaluation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = ((624, 6857801) if "arm64" in target else (800, 15050490)
                        if "riscv64" in target else (528, 12077240))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG evaluation bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG evaluation Sail fetch suffix differs")


def validate_kzg_quotient_in_domain_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_quotient_in_domain_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgQuotientInDomain.lean":
        raise ValueError("KZG in-domain quotient proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.QuotientInDomain.reference", "EthLib.Cryptography.Kzg.computeQuotientEvalWithinDomain",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG in-domain quotient EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, steps = ((624, 7530281) if "arm64" in target else (768, 16563411)
                        if "riscv64" in target else (528, 12997538))
        if budgets[target] != (stack, steps):
            raise ValueError(f"KZG in-domain quotient bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("KZG in-domain quotient Sail fetch suffix differs")


def validate_kzg_batch_inverse_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_batch_inverse_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgBatchInverse.lean":
        raise ValueError("KZG batch inverse proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.Kzg.BatchInverse.reference", "EthLib.Cryptography.Bls.Fr.batchInverse",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG batch inverse EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, fixed, per_element = ((352, 117603, 741) if "arm64" in target else (464, 222920, 1305)
                                 if "riscv64" in target else (336, 160455, 948))
        if budgets[target] != (stack, {"fixed": fixed, "per_element": per_element}):
            raise ValueError(f"KZG batch inverse bounds differ for {target}")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG batch inverse Sail fetch suffix differs")


def validate_bls_key_cache_fill_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_key_cache_fill_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsKeyCacheFill.lean":
        raise ValueError("BLS key cache fill proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.BlsKeyCacheFill.reference", "EthLib.Cryptography.Bls.G1.keyValidatePoint",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS key cache fill EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, fixed, per_key = ((2880, 29, 8559381) if "arm64" in target else (3024, 40, 16645771)
                                 if "riscv64" in target else (2720, 28, 8269554 if target.endswith("-sha") else 11691684))
        if budgets[target] != (stack, {"fixed": fixed, "per_key": per_key}):
            raise ValueError(f"BLS key cache fill bounds differ for {target}")
    if scope["riscv64_serial"] != "Crypto.BlsKeyCacheFill.RISCV64.serial":
        raise ValueError("BLS key cache fill serial frame claim differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS key cache fill Sail fetch suffix differs")


def validate_bls_eth_aggregate_pubkeys_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_eth_aggregate_pubkeys_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsEthAggregatePubkeys.lean":
        raise ValueError("BLS compressed public key aggregation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.BlsEthAggregatePubkeys.reference", "EthLib.Cryptography.Bls.Signatures.ethAggregatePubkeys",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS compressed public key aggregation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, fixed, per_key = ((3408, 233057, 8569071) if "arm64" in target else (3520, 505688, 16664737)
                                 if "riscv64" in target else (3216, 502733 if target.endswith("-sha") else 504065, 8278640 if target.endswith("-sha") else 11704766))
        if budgets[target] != (stack, {"fixed": fixed, "per_key": per_key}):
            raise ValueError(f"BLS compressed public key aggregation bounds differ for {target}")
    if scope["riscv64_serial"] != "Crypto.BlsEthAggregatePubkeys.RISCV64.serial":
        raise ValueError("BLS compressed public key aggregation serial frame claim differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS compressed public key aggregation Sail fetch suffix differs")


def validate_bls_aggregate_keys_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_aggregate_keys_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsAggregateKeys.lean":
        raise ValueError("BLS public key aggregation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.BlsAggregateKeys.reference", "EthLib.Cryptography.Bls.Signatures.aggregatePubkeyPoint",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS public key aggregation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    for target in proof.claims:
        stack, fixed, per_key = ((3168, 64, 8569071) if "arm64" in target else (3264, 255, 16664737)
                                 if "riscv64" in target else (3008, 139, 8278640 if target.endswith("-sha") else 11704766))
        if budgets[target] != (stack, {"fixed": fixed, "per_key": per_key}):
            raise ValueError(f"BLS public key aggregation bounds differ for {target}")
    if scope["riscv64_serial"] != "Crypto.BlsAggregateKeys.RISCV64.serial":
        raise ValueError("BLS public key aggregation serial frame claim differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS public key aggregation Sail fetch suffix differs")


def validate_bls_sk_to_pk_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_sk_to_pk_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsSkToPk.lean":
        raise ValueError("BLS public key derivation proof scope differs")
    ref = scope["reference"]
    if (ref["entry"], ref["upstream_entry"], ref["ethlib_commit"]) != (
            "Crypto.BlsSkToPk.reference", "EthLib.Cryptography.Bls.Signatures.skToPk",
            "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS public key derivation EthLib reference differs")
    budgets = {target: (row["stack_bytes"], row["step_bound"]) for target, row in scope["targets"].items()}
    if budgets != {target: ((2368, 4393980) if "arm64" in target else (2480, 8556994)
                           if "riscv64" in target else (2272, 4335503 if target.endswith("-sha") else 6046901))
                   for target in proof.claims}:
        raise ValueError("BLS public key derivation bounds differ")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS public key derivation Sail fetch suffix differs")


def validate_bls_iso_map_g2_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_iso_map_g2_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsIsoMapG2.lean":
        raise ValueError("BLS G2 isogeny proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.HashToCurve.isoMapG2", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS G2 isogeny EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS G2 isogeny Sail fetch suffix differs")


def validate_bls_swu_g_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_swu_g_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsSwuG.lean":
        raise ValueError("BLS SWU polynomial proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.HashToCurve.simpleSwu (step 4)", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS SWU polynomial EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS SWU polynomial Sail fetch suffix differs")


def validate_bls_fp12_cyclotomic_pow_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_cyclotomic_pow_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12CyclotomicPow.lean":
        raise ValueError("BLS degree-twelve field cyclotomic exponentiation proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12 (CommRing natural power)", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field cyclotomic exponentiation EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("BLS degree-twelve field cyclotomic exponentiation Sail fetch suffix differs")


def validate_bls_fp12_frobenius_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_frobenius_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12Frobenius.lean":
        raise ValueError("BLS degree-twelve field Frobenius proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.frobenius", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field Frobenius EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1301":
        raise ValueError("BLS degree-twelve field Frobenius Sail fetch suffix differs")


def validate_bls_fp12_square_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp12_square_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp12Square.lean":
        raise ValueError("BLS degree-twelve field squaring proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp12.square", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-twelve field squaring EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS degree-twelve field squaring Sail fetch suffix differs")


def validate_bls_fp6_mul_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fp6_mul_equal"]
    claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for target, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFp6MulStandard.lean":
        raise ValueError("BLS degree-six field multiplication proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.Fp6.mul", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS degree-six field multiplication EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
        raise ValueError("BLS degree-six field multiplication Sail fetch suffix differs")


def bls_g1_affine_checks():
    return {
        "native_profiles": ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")],
        "linked_mutations": ["PASS rejected " + name + " mutation" for name in
                             ("wrong-affine-call", "wrong-affine-wrapper", "wrong-inverse-exponent")],
        "arm64_fpcr_replayed": [
            "Crypto.BlsG1Affine.ARM64.Ambient.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_g1_affine_test_evidence(output):
    checks = bls_g1_affine_checks()
    stem = "bls-g1-affine"
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("G1 affine typed statement log differs")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != ["BLS G1 affine reference vectors passed"]:
        raise ValueError("G1 affine Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError("G1 affine FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: 71 direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError("G1 affine direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("G1 affine production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases
                or "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"G1 affine production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError("G1 affine linked mutation evidence differs")
    return checks


def bls_g2_affine_checks():
    return {
        "native_profiles": ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")],
        "linked_mutations": ["PASS rejected " + name + " mutation" for name in
                             ("wrong-affine-call", "wrong-affine-copy", "wrong-return-fetch-suffix")],
        "arm64_fpcr_replayed": [
            "Crypto.BlsG2Affine.ARM64.Ambient.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_g2_affine_test_evidence(output):
    checks = bls_g2_affine_checks()
    stem = "bls-g2-affine"
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("G2 affine typed statement log differs")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != ["BLS G2 affine reference vectors passed"]:
        raise ValueError("G2 affine Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError("G2 affine FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: 75 direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError("G2 affine direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("G2 affine production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases
                or "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"G2 affine production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError("G2 affine linked mutation evidence differs")
    return checks


def bls_g2_compress_checks():
    return {
        "native_profiles": ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")],
        "linked_mutations": ["PASS rejected " + name for name in (
            "replacement ELF call relocation", "first serialization call", "second serialization call",
            "wrapper byte", "return fetch suffix", "accelerated sign constant", "serialization child", "affine child",
        )],
        "arm64_fpcr_replayed": [
            "Crypto.BlsG2Compress.ARM64.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_g2_compress_test_evidence(output):
    checks = bls_g2_compress_checks()
    stem = "bls-g2-compress"
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("G2 compression typed statement log differs")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != ["BLS G2 compression reference vectors passed"]:
        raise ValueError("G2 compression Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError("G2 compression FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: 81 direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError("G2 compression direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("G2 compression production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases
                or "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"G2 compression production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError("G2 compression linked mutation evidence differs")
    return checks


def bls_psi2_checks():
    return {
        "native_profiles": ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")],
        "linked_mutations": ["PASS rejected " + name for name in (
            "affine relocation", "accelerated scale call", "accelerated negation call",
            "wrapper instruction", "scalar constant", "Montgomery one", "return fetch suffix",
            "scalar multiplication child", "Fp2 negation child", "affine child",
        )],
        "arm64_fpcr_replayed": [
            "Crypto.BlsPsi2.ARM64.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_psi2_test_evidence(output):
    checks = bls_psi2_checks()
    stem = "bls-psi2"
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("G2 psi2 typed statement log differs")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != ["BLS G2 psi2 reference vectors passed"]:
        raise ValueError("G2 psi2 Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError("G2 psi2 FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: 75 direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError("G2 psi2 direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("G2 psi2 production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases
                or "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"G2 psi2 production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError("G2 psi2 linked mutation evidence differs")
    return checks


def bls_psi_checks():
    return {
        "native_profiles": ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")],
        "linked_mutations": ["PASS rejected affine relocation"] + [
            f"PASS {profile} rejected {mutation}"
            for profile in sorted(BLS_PSI.claims)
            for mutation in (
                "wrapper instruction", "incoming clear-cofactor call",
                *(f"outgoing call {i}" for i in range(5)),
                "Multipliers", "One", "crypto_bls_g2_affine", "crypto_bls_fp2_mul", "crypto_bls_fp_neg",
                *(("return fetch suffix",) if profile == "linux-riscv64" else ()),
            )
        ],
        "arm64_fpcr_replayed": [
            "Crypto.BlsPsi.ARM64.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_psi_test_evidence(output):
    checks = bls_psi_checks()
    stem = "bls-psi"
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("G2 psi typed statement log differs")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != ["BLS G2 psi reference vectors passed"]:
        raise ValueError("G2 psi Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError("G2 psi FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: 75 direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError("G2 psi direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError("G2 psi production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        if ("PASS bls-generated.bin: 391 cases" not in cases or "PASS bls-official.bin: 130 cases" not in cases
                or "PASS abi crypto_bls_verify: kept registers, stack pointer and flags" not in cases
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"G2 psi production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError("G2 psi linked mutation evidence differs")
    return checks


def bls_g2_group_checks(proof):
    operation = {BLS_XMD.name: "XMD", BLS_EXPAND_MESSAGE_XMD.name: "expand message XMD",
                 BLS_FAST_VERIFY.name: "fast verification", KZG_VERIFY_BLOB_KZG_PROOF.name: "KZG blob verification", KZG_VERIFY_KZG_PROOF.name: "KZG proof verification", KZG_VERIFY_IMPL.name: "KZG verifier", KZG_TRUSTED_SETUP_OF_BYTES.name: "trusted setup", BLS_ETH_FAST_AGGREGATE_VERIFY.name: "Ethereum fast aggregate verification", BLS_FAST_AGGREGATE_VERIFY_CACHED.name: "cached fast aggregate verification", BLS_FAST_AGGREGATE_VERIFY.name: "fast aggregate verification", BLS_VERIFY.name: "verification", BLS_CORE_VERIFY.name: "core verification", BLS_CORE_VERIFY_POINT.name: "core point verification", BLS_PAIRING_CHECK.name: "pairing check", BLS_MILLER_LOOP.name: "Miller loop", BLS_SIGN.name: "signing",
                 BLS_HASH_TO_G2.name: "hash-to-G2",
                 BLS_HASH_TO_G2_POINT.name: "hash-to-G2 point",
                 BLS_SIMPLE_SWU.name: "simple SWU", BLS_AGGREGATE.name: "aggregate", BLS_MILLER_DOUBLE.name: "Miller double", BLS_MILLER_ADD.name: "Miller add",
                 BLS_G2_DECODE.name: "decode",
                 BLS_G2_UNCOMPRESS.name: "uncompression",
                 BLS_G2_IN_SUBGROUP.name: "subgroup membership",
                 BLS_CLEAR_COFACTOR.name: "cofactor clearing",
                 BLS_G2_MUL_NEG_X.name: "signed-parameter multiplication",
                 BLS_G2_MUL.name: "scalar multiplication", BLS_G2_ADD.name: "addition",
                 BLS_G2_DOUBLE.name: "doubling"}[proof.name]
    profiles = ["linux-" + p for p in ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")]
    if proof in (BLS_XMD, BLS_EXPAND_MESSAGE_XMD):
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {10 if p == 'linux-riscv64' else 8} corruptions rejected"
                                 for p in sorted(proof.claims)],
            "arm64_fpcr_replayed": ["Crypto.BlsXmd.ARM64.Path.scheduled",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_FAST_VERIFY:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {11 if p == 'linux-riscv64' else 9} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsFastVerify.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is KZG_VERIFY_BLOB_KZG_PROOF:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {24 if p == 'linux-riscv64' else 23 if 'arm64' in p else 22} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.Call.realize",
                                    "Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.Scheduled.preservesFPCR"],
        }
    if proof is KZG_VERIFY_KZG_PROOF:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {19 if p == 'linux-riscv64' else 17} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.Kzg.VerifyKzgProof.ARM64.Stages.Call.realize",
                                    "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is KZG_VERIFY_IMPL:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {32 if p == 'linux-riscv64' else 31} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.Kzg.VerifyImpl.ARM64.Stages.Call.realize",
                                    "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is KZG_TRUSTED_SETUP_OF_BYTES:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {14 if p == 'linux-riscv64' else 12} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.Call.realize",
                                    "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is BLS_ETH_FAST_AGGREGATE_VERIFY:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {10 if p == 'linux-riscv64' else 8} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsEthFastAggregateVerify.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_FAST_AGGREGATE_VERIFY_CACHED:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {13 if p == 'linux-riscv64' else 11} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsFastAggregateVerifyCached.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_FAST_AGGREGATE_VERIFY:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {9 if p == 'linux-riscv64' else 7} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsFastAggregateVerify.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_VERIFY:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {9 if p == 'linux-riscv64' else 7} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsVerify.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_CORE_VERIFY:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {23 if p == 'linux-riscv64' else 21} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsCoreVerify.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_CORE_VERIFY_POINT:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {21 if p == 'linux-riscv64' else 19} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsCoreVerifyPoint.ARM64.Stages.Call.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_PAIRING_CHECK:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {20 if p == 'linux-riscv64' else 18} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsPairingCheck.ARM64.Call.realize",
                                    "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is BLS_MILLER_LOOP:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {18 if p == 'linux-riscv64' else 17} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsMillerLoop.ARM64.Call.realize",
                                    "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is BLS_SIGN:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {17 if p == 'linux-riscv64' else 15} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsSign.ARM64.Stages.Serial.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_HASH_TO_G2:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {12 if p == 'linux-riscv64' else 10} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsHashToG2.ARM64.Stages.Serial.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_HASH_TO_G2_POINT:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {20 if p == 'linux-riscv64' else 18} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsHashToG2Point.ARM64.Stages.Serial.realize",
                                    "Crypto.BlsXmd.ARM64.Schedule.preservesFPCR"],
        }
    if proof is BLS_SIMPLE_SWU:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {40 if p == 'linux-riscv64' else 38} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsSimpleSwu.ARM64.referenceWithFPCR",
                                    "Crypto.BlsSimpleSwu.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is BLS_AGGREGATE:
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {16 if p == 'linux-riscv64' else 14} corruptions rejected" for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsAggregate.ARM64.referenceWithFPCR",
                                    "Crypto.BlsAggregate.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof in (BLS_MILLER_DOUBLE, BLS_MILLER_ADD):
        count = 39 if proof is BLS_MILLER_DOUBLE else 24
        return {
            "native_profiles": profiles,
            "linked_mutations": [f"{p}: {count + 2 if p == 'linux-riscv64' else count} corruptions rejected"
                                 for p in profiles],
            "arm64_fpcr_replayed": ["Crypto.BlsMiller.ARM64.scheduledFPCR",
                                    "Crypto.BlsMiller.ARM64.FramedSchedule.preservesFPCR"],
        }
    if proof is BLS_G2_DECODE:
        mutations = [f"{p}: {8 if p == 'linux-riscv64' else 6} corruptions rejected" for p in profiles]
    elif proof is BLS_G2_UNCOMPRESS:
        mutations = [f"{p}: {21 if p == 'linux-riscv64' else 19} corruptions rejected" for p in profiles]
    else:
        mutations = [
            f"PASS {profile} rejected G2 {operation} image, calls and child mutations"
            for profile in sorted(proof.claims)
        ]
    return {
        "native_profiles": profiles,
        "linked_mutations": mutations,
        "arm64_fpcr_replayed": [
            f"Crypto.{proof.namespace}.ARM64.scheduled_fpcr",
            "Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
        ],
    }


def bls_g2_group_test_evidence(output, proof):
    checks = bls_g2_group_checks(proof)
    stem = proof.name
    operation = {BLS_XMD.name: "XMD", BLS_EXPAND_MESSAGE_XMD.name: "expand message XMD",
                 BLS_FAST_VERIFY.name: "fast verification", KZG_VERIFY_BLOB_KZG_PROOF.name: "KZG blob verification", KZG_VERIFY_KZG_PROOF.name: "KZG proof verification", KZG_VERIFY_IMPL.name: "KZG verifier", KZG_TRUSTED_SETUP_OF_BYTES.name: "trusted setup", BLS_ETH_FAST_AGGREGATE_VERIFY.name: "Ethereum fast aggregate verification", BLS_FAST_AGGREGATE_VERIFY_CACHED.name: "cached fast aggregate verification", BLS_FAST_AGGREGATE_VERIFY.name: "fast aggregate verification", BLS_VERIFY.name: "verification", BLS_CORE_VERIFY.name: "core verification", BLS_CORE_VERIFY_POINT.name: "core point verification", BLS_PAIRING_CHECK.name: "pairing check", BLS_MILLER_LOOP.name: "Miller loop", BLS_SIGN.name: "signing",
                 BLS_HASH_TO_G2.name: "hash-to-G2",
                 BLS_HASH_TO_G2_POINT.name: "hash-to-G2 point",
                 BLS_SIMPLE_SWU.name: "simple SWU", BLS_AGGREGATE.name: "aggregate", BLS_MILLER_DOUBLE.name: "Miller double", BLS_MILLER_ADD.name: "Miller add",
                 BLS_G2_DECODE.name: "decode",
                 BLS_G2_UNCOMPRESS.name: "uncompression",
                 BLS_G2_IN_SUBGROUP.name: "subgroup membership",
                 BLS_CLEAR_COFACTOR.name: "cofactor clearing",
                 BLS_G2_MUL_NEG_X.name: "signed-parameter multiplication",
                 BLS_G2_MUL.name: "scalar multiplication", BLS_G2_ADD.name: "addition",
                 BLS_G2_DOUBLE.name: "doubling"}[proof.name]
    count = {"bls-xmd": 112, "bls-expand-message-xmd": 240, "bls-fast-verify": 216, "kzg-verify-blob-kzg-proof": 30, "kzg-verify-kzg-proof": 32, "kzg-verify-impl": 48, "kzg-trusted-setup-of-bytes": 28, "bls-eth-fast-aggregate-verify": 2416, "bls-fast-aggregate-verify-cached": 488, "bls-fast-aggregate-verify": 864, "bls-verify": 480, "bls-core-verify": 120, "bls-core-verify-point": 96, "bls-pairing-check": 20, "bls-miller-loop": 16, "bls-sign": 192, "bls-hash-to-g2": 256, "bls-hash-to-g2-point": 64, "bls-simple-swu": 100, "bls-aggregate": 284, "bls-miller-double": 276, "bls-miller-add": 828, "bls-g2-decode": 974, "bls-g2-uncompress": 974, "bls-g2-in-subgroup": 93, "bls-clear-cofactor": 92, "bls-g2-mul-neg-x": 92, "bls-g2-mul": 70, "bls-g2-add": 644, "bls-g2-double": 92}[proof.name]
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError(f"G2 {operation} typed statement log differs")
    label = operation if proof in (KZG_VERIFY_BLOB_KZG_PROOF, KZG_VERIFY_KZG_PROOF, KZG_VERIFY_IMPL, KZG_TRUSTED_SETUP_OF_BYTES, BLS_ETH_FAST_AGGREGATE_VERIFY, BLS_FAST_AGGREGATE_VERIFY_CACHED, BLS_FAST_AGGREGATE_VERIFY, BLS_FAST_VERIFY, BLS_VERIFY, BLS_CORE_VERIFY, BLS_CORE_VERIFY_POINT, BLS_PAIRING_CHECK, BLS_MILLER_LOOP, BLS_SIGN, BLS_HASH_TO_G2, BLS_HASH_TO_G2_POINT, BLS_SIMPLE_SWU, BLS_XMD, BLS_EXPAND_MESSAGE_XMD, BLS_AGGREGATE, BLS_MILLER_DOUBLE, BLS_MILLER_ADD) else f"G2 {operation}"
    expected_vectors = ("16 EthLib KZG blob verification vectors passed" if proof is KZG_VERIFY_BLOB_KZG_PROOF
                        else "16 EthLib KZG proof verification vectors passed" if proof is KZG_VERIFY_KZG_PROOF
                        else "24 EthLib KZG verifier vectors passed" if proof is KZG_VERIFY_IMPL
                        else "14 EthLib trusted setup vectors passed" if proof is KZG_TRUSTED_SETUP_OF_BYTES
                        else "604 EthLib Ethereum fast aggregate verification vectors passed" if proof is BLS_ETH_FAST_AGGREGATE_VERIFY
                        else "216 EthLib cached fast aggregate verification vectors passed" if proof is BLS_FAST_AGGREGATE_VERIFY_CACHED
                        else "216 EthLib fast aggregate verification vectors passed" if proof is BLS_FAST_AGGREGATE_VERIFY
                        else "54 EthLib fast verification vectors passed" if proof is BLS_FAST_VERIFY
                        else "120 EthLib verification vectors passed" if proof is BLS_VERIFY
                        else "30 EthLib core verification vectors passed" if proof is BLS_CORE_VERIFY
                        else "24 EthLib point verification vectors passed" if proof is BLS_CORE_VERIFY_POINT
                        else f"BLS {label} reference vectors passed")
    if (output / f"{stem}-vectors.log").read_text().splitlines() != [expected_vectors]:
        raise ValueError(f"G2 {operation} Lean reference vector log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    kernel = (output / f"{stem}-fpcr-kernel.log").read_text()
    if frames != checks["arm64_fpcr_replayed"] or re.findall(r"^KERNEL PASS ([\w.]+)$", kernel, re.M) != frames:
        raise ValueError(f"G2 {operation} FPCR audit or fresh replay differs")
    direct = (output / f"{stem}-direct.log").read_text().splitlines()
    if direct != [f"{p}: {count} direct ABI vectors passed" for p in checks["native_profiles"]]:
        raise ValueError(f"G2 {operation} direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError(f"G2 {operation} production profiles differ")
    for index, heading in enumerate(headings):
        end = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:end]
        required = (("PASS kzg-generated.bin: 9 cases", "PASS kzg-official.bin: 303 cases",
                     "PASS abi crypto_kzg_trusted_setup_of_bytes: kept registers, stack pointer and flags")
                    if proof is KZG_TRUSTED_SETUP_OF_BYTES else
                    ("PASS kzg-generated.bin: 9 cases", "PASS kzg-official.bin: 303 cases",
                     "PASS abi crypto_kzg_verify_blob_kzg_proof: kept registers, stack pointer and flags")
                    if proof is KZG_VERIFY_BLOB_KZG_PROOF else
                    ("PASS kzg-generated.bin: 9 cases", "PASS kzg-official.bin: 303 cases",
                     "PASS abi crypto_kzg_verify_kzg_proof: kept registers, stack pointer and flags")
                    if proof in (KZG_VERIFY_KZG_PROOF, KZG_VERIFY_IMPL) else
                    ("PASS bls-generated.bin: 391 cases", "PASS bls-official.bin: 130 cases",
                     "PASS abi crypto_bls_verify: kept registers, stack pointer and flags"))
        if (any(line not in cases for line in required)
                or any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"{proof.name} production evidence differs for {heading}")
    if (output / f"{stem}-mutations.log").read_text().splitlines() != checks["linked_mutations"]:
        raise ValueError(f"G2 {operation} linked mutation evidence differs")
    return checks


def bls_fp2_inverse_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-scalar-target", "wrong-return-fetch-suffix",
                 "wrong-negation-modulus", "wrong-fp6-inverse-caller-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp2Inverse.ARM64.FramedSchedule.preservesFPCR"],
    }


BLS_FP2_SQRT_VECTOR_DIGEST = "77c0edbbd5c8b64c292d6407ed2935db53d32bfddac8ff0dee3d9cf390e1c07e"


BLS_G1_ADD_AFFINE_VECTOR_DIGEST = "0594e388859bc850a80c57a489e4031df40383aba633be6ed33e710692525533"

BLS_FP6_INVERSE_VECTOR_DIGEST = "8686099262c7e4e9180e780f37d5f97e9cd56596f612a1fa8d2a2931f5a6d0af"

BLS_FP12_INVERSE_VECTOR_DIGEST = "5560145868116d97bd114c49a9b37705d4953542ae9a6dd674b6e12211332e38"

BLS_FP12_MUL_VECTOR_DIGEST = "e2f876dc6db74db02dea53820166176ccc2e552b996acfcc5a67af8f48f5ed71"

BLS_FP12_CYCLOTOMIC_SQUARE_VECTOR_DIGEST = "dd916a444c7c5158f3b7850333ab52bdacf25ef39c6aee01ed2b672580e393a8"

BLS_FP12_MUL_LINE_VECTOR_DIGEST = "114d8734f917b32f41248c39a9f011d9bd289bd27c67e7cebb1449d8af82872f"

BLS_FINAL_EXPONENTIATION_VECTOR_DIGEST = "bbb792565ef116ad692e87fd933efd8f2a0ba34f2700c667213ba6eac0931b02"

KZG_INTERPOLATE_VECTOR_DIGEST = "0f8c9e12633e2059c1ba564ab8db8de4ac0bfc2a567e6d20461580c95cf4a9c9"
KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE_VECTOR_DIGEST = "92232b744874c576abe63718070eecb24e6781a7ccb9f2a92562d7607eb0369a"
KZG_COMPUTE_CHALLENGE_VECTOR_DIGEST = "fa3ef9c9939be1e165785a354607b9105a01fee0677ee4c6bc8a48e7ee21c332"
KZG_COMPUTE_BLOB_KZG_PROOF_VECTOR_DIGEST = "8119e42d1d13825ea453397f88ed64480a072466d15ccbba0ba529317ad2da0a"
KZG_COMPUTE_KZG_PROOF_VECTOR_DIGEST = "dbefbeb5995ba02f2a43993f148182df554d857588ab4b84407f34e46e61c497"
KZG_BLOB_TO_KZG_COMMITMENT_VECTOR_DIGEST = "276d401a168a48e3faf2cf3cf71d74279e343ab52055cc74e41a48ab071ce7e9"
KZG_COMPUTE_CELLS_AND_KZG_PROOFS_VECTOR_DIGEST = "a6d76ac549b71f0147b178852be0089efc268e99da74cb1f868888109bbfdd0a"
KZG_COMPUTE_CELLS_VECTOR_DIGEST = "67e841e521c28a7252eb1a83c1b721793ca1c254726526c132df555a9e93dffe"
KZG_EXTENDED_CELLS_VECTOR_DIGEST = "d2ec206a7983bb52269a44c90d377e34acc54dd268bb0837b1798dbae2815647"
KZG_COSET_FFT_VECTOR_DIGEST = "607739d67e49a39e43afc2fd125b0a5d018017c95d236a86327807cbe62fd6c5"
KZG_EVAL_TO_COEFF_VECTOR_DIGEST = "7a6fbb3fac3c54b59f053e7d9ef8d7bce71c7ee3bfa73e13ef629afdefff0f3f"
KZG_G1_LINCOMB_VECTOR_DIGEST = "6914d05b6489cb296052aa8bd18855d66ed2f9675622973c7cbb45fbc25fdd76"
KZG_G1_FFT_VECTOR_DIGEST = "588d172bcb74207c50ddbde5ef6cca9457fca4c00e2daf2d931eab4df0af856f"
KZG_FFT_VECTOR_DIGEST = "9ce1a4f66deaf7600355818c7da547c4b94565a0132819799f25e864f540f1d9"
KZG_FK20_VECTOR_DIGEST = "8f3dc2e18f00d293c2c2c1c00e311ee41855a8cbbaf73ae7484357c29128ffbf"
KZG_PROOF_IMPL_VECTOR_DIGEST = "4e51b47402ccb85c398ce179494b0c9b582bcefd4fcc251f16fdc15576603073"
KZG_EVALUATE_VECTOR_DIGEST = "9e7c0c33f319e42b65f7f96693b293c451e58c82db8d1305440df7df5bc2c1ca"
KZG_QUOTIENT_IN_DOMAIN_VECTOR_DIGEST = "b56e4d08cc7942b26b6be249fb210d6276ce139ac079dba02c62a07506f0a108"
KZG_BATCH_INVERSE_VECTOR_DIGEST = "9d7a0e6d2aa4fcce60dedafeb196d74659e73db3dd6269adffe28d03d7848445"
BLS_KEY_CACHE_FILL_VECTOR_DIGEST = "cf5e4b2726a6a02496f959597fb7e0a53e73ae70ac27f34c3a7d0224e673b71b"
BLS_ETH_AGGREGATE_PUBKEYS_VECTOR_DIGEST = "8871a12a0ca3c9a96dcc65b91836dadba62d87243e77ca95c6aee27d947e8f7f"
BLS_AGGREGATE_KEYS_VECTOR_DIGEST = "15ea8524ec62c8a344f7f42c3b1fc3fc8ff8525cfe021a014f21ae1cb981ff33"
BLS_SK_TO_PK_VECTOR_DIGEST = "38f3bede0e5ca1cc1c0de57f53c98d0e89b20edc1cfe98f8b59387253dde3078"
BLS_ISO_MAP_G2_VECTOR_DIGEST = "5064c3fc975e08a760cf6a72a1bfdf04572a11beaffcf9cda71466f516e3f476"
BLS_SWU_G_VECTOR_DIGEST = "f8d870a6cbdb585b9994170b59340d3b00b6c3e853f7695d1e7c09906772c232"

BLS_FP12_CYCLOTOMIC_POW_VECTOR_DIGEST = "b3f4b2f562dc11a2f19d81095d683efb24943363e3f747481036e1d25c852128"

BLS_FP12_FROBENIUS_VECTOR_DIGEST = "8d38542c1b151cd42ffd92fc5bea71c5d525fd0ef51fc69ab2e00e7631075750"

BLS_FP12_SQUARE_VECTOR_DIGEST = "c65971a21ddc9fc150373301128657d170979c12bf5f42ee34a500f7f35a8d22"

BLS_FP6_MUL_VECTOR_DIGEST = "7e8c613996d504f8b58b55c0e552b5adfb557f66e35cfd9dee902e1bfcc01285"


P256_ECDH_VECTOR_DIGEST = "c3b0db4df106638968f84ccdcd5576ddba1e4afaac95e421ae3715fdefc68de0"


def p256_ecdh_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    sites = ("loadSite", "mulSite", "affineSite", "orderSite", "peerBranch", "rejectSite",
             "rejectTarget", "return", "crypto_p256_point_load", "crypto_p256_point_mul",
             "crypto_p256_point_affine", "order")
    mutations = [f"{profile}-{name}" for profile in profiles for name in sites]
    mutations.extend(f"riscv64-crypto_p256_{name}-suffix"
                     for name in ("ecdh", "point_load", "point_mul", "point_affine"))
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.P256.ECDH.ARM64.FramedSchedule.preservesFPCR"],
    }


P256_POINT_LOAD_VECTOR_DIGEST = "a969c78aa138a64caf50ff4bb02edfa0a00a5499b4c03f59b8c7881b70f6784f"


def p256_point_load_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-multiply-call", "wrong-return-fetch-suffix",
                 "wrong-coefficient", "wrong-ecdh-output")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.P256.PointLoad.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp2_sqrt_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-scalar-target", "wrong-return-fetch-suffix",
                 "wrong-half-constant", "wrong-swu-caller-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp2Sqrt.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_g1_add_affine_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-scalar-target", "wrong-return-fetch-suffix",
                 "wrong-double-target", "wrong-montgomery-one",
                 "wrong-aggregate-output", "wrong-cache-output")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsG1AddAffine.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp6_inverse_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-square-target", "wrong-return-fetch-suffix", "wrong-inverse-target",
                 "wrong-mul-image", "wrong-parent-target", "wrong-parent-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp6Inverse.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_inverse_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-product-target", "wrong-return-fetch-suffix", "wrong-inverse-target",
                 "wrong-mul-image", "wrong-parent-target", "wrong-parent-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12Inverse.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_mul_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-product-target", "wrong-return-fetch-suffix", "wrong-add-target",
                 "wrong-mul-image") + tuple(
        f"wrong-crypto_bls_{parent}-{site}-{field}"
        for parent, offsets in (("fp12_cyclotomic_pow", (630,)),
                                ("final_exponentiation", (102, 165, 287, 388, 434, 458)),
                                ("pairing_check", (865,)))
        for site in offsets for field in ("target", "argument"))
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12MulStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_cyclotomic_square_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-product-target", "wrong-return-fetch-suffix", "wrong-add-target",
                 "wrong-mul-image", "wrong-parent-target", "wrong-parent-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12CyclotomicSquareStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_mul_line_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-product-target", "wrong-return-fetch-suffix", "wrong-add-target",
                 "wrong-mul-image") + tuple(
        f"wrong-{isa}-{site}-{field}"
        for isa, count in (("arm64", 2), ("x86_64", 2), ("riscv64", 1))
        for site in range(count) for field in ("target", "argument"))
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12MulLineStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_final_exponentiation_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ([f"{i}-call" for i in range(20)] +
             [f"crypto_bls_fp12_{child}" for child in ("inverse", "conjugate", "mul", "frobenius", "cyclotomic_pow")] +
             [f"exponent-{i}" for i in range(3)] + ["0-target", "0-argument"])
    mutations = ["wrong-return-fetch-suffix"] + [
        f"wrong-{profile}-{case}"
        for profile in ("arm64", "x86_64", "x86_64-sha", "riscv64") for case in cases]
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFinalExponentiation.ARM64.FramedSchedule.preservesFPCR"],
    }


def kzg_interpolate_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("root order", "array length", "stride", "inverse flag")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("roots_of_unity", "bit_reversal", "fft", "fr_inverse", "shift_vals")
    for profile in profiles:
        offsets = ((48, 64, 84, 96, 112) if profile.startswith("arm64") else
                   (44, 66, 90, 104, 126) if profile == "riscv64" else
                   (33, 55, 80, 95, 117))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.Interpolate.ARM64.execution_framed"],
    }


def kzg_compute_verify_cell_kzg_proof_batch_challenge_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("validate_g1", "check_cell_indices", "validate_g1", "blob_to_poly", "cell_challenge", "fr_to_bytes")
    for profile in profiles:
        offsets = ((220, 276, 308, 348, 412, 428) if profile.startswith("arm64") else
                   (202, 244, 270, 306, 374, 386) if profile == "riscv64" else
                   (232, 292, 338, 405, 461, 480))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.execution_framed"],
    }


def kzg_compute_challenge_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("blob_to_poly", "validate_g1", "challenge", "fr_to_bytes")
    for profile in profiles:
        if profile.startswith("arm64"):
            mutations.append(f"PASS rejected {profile} challenge capacity mutation")
        offsets = ((80, 100, 136, 148) if profile.startswith("arm64") else
                   (64, 80, 126, 144) if profile == "riscv64" else
                   (67, 86, 123, 139))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeChallenge.ARM64.execution_framed"],
    }


def kzg_compute_blob_kzg_proof_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_validate_g1", "kzg_blob_to_poly", "kzg_challenge", "kzg_proof_impl", "bls_g1_compress")
    for profile in profiles:
        if profile.startswith("arm64"):
            mutations.append(f"PASS rejected {profile} challenge capacity mutation")
        offsets = ((80, 100, 136, 164, 176) if profile.startswith("arm64") else
                   (68, 86, 114, 136, 146) if profile == "riscv64" else
                   (70, 97, 133, 172, 187))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeBlobKzgProof.ARM64.execution_framed"],
    }


def kzg_compute_kzg_proof_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_blob_to_poly", "kzg_fr_from_bytes", "kzg_proof_impl", "bls_g1_compress", "kzg_fr_to_bytes")
    for profile in profiles:
        offsets = ((88, 108, 140, 152, 164) if profile.startswith("arm64") else
                   (68, 86, 110, 120, 130) if profile == "riscv64" else
                   (76, 95, 139, 154, 169))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeKzgProof.ARM64.execution_framed"],
    }


def kzg_blob_to_kzg_commitment_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_blob_to_poly", "kzg_g1_lincomb", "bls_g1_compress")
    for profile in profiles:
        offsets = ((80, 152, 164) if profile.startswith("arm64") else
                   (64, 120, 128) if profile == "riscv64" else
                   (71, 142, 158))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.BlobToKzgCommitment.ARM64.execution_framed"],
    }


def kzg_compute_cells_and_kzg_proofs_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("blob_to_poly", "eval_to_coeff", "fk20")
    for profile in profiles:
        offsets = ((84, 100, 124) if profile.startswith("arm64") else
                   (66, 82, 102) if profile == "riscv64" else
                   (70, 89, 113))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64.execution_framed"],
    }


def kzg_compute_cells_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("field count",)
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("blob_to_poly", "eval_to_coeff", "extended_cells")
    for profile in profiles:
        offsets = ((76, 96, 116) if profile.startswith("arm64") else
                   (62, 80, 96) if profile == "riscv64" else
                   (57, 79, 100))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ComputeCells.ARM64.execution_framed"],
    }


def kzg_extended_cells_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("root order", "array length", "stride", "inverse flag")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("roots_of_unity", "fft", "bit_reversal", "fr_to_bytes")
    for profile in profiles:
        offsets = ((92, 112, 128, 144) if profile.startswith("arm64") else
                   (72, 96, 118, 128) if profile == "riscv64" else
                   (65, 90, 112, 129))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.ExtendedCells.ARM64.execution_framed"],
    }


def kzg_coset_fft_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("forward factor", "inverse factor")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("shift_vals", "fft", "fft", "shift_vals")
    for profile in profiles:
        offsets = ((56, 76, 84, 100) if profile.startswith("arm64") else
                   (52, 64, 70, 86) if profile == "riscv64" else
                   (41, 58, 65, 83))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.CosetFft.ARM64.execution_framed"],
    }


def kzg_eval_to_coeff_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("root order", "array length", "stride", "inverse flag")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("roots_of_unity", "bit_reversal", "fft")
    for profile in profiles:
        offsets = ((48, 64, 84) if profile.startswith("arm64") else
                   (44, 66, 90) if profile == "riscv64" else
                   (33, 55, 80))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": ["Crypto.Kzg.EvalToCoeff.ARM64.execution_framed"],
    }


def kzg_g1_lincomb_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("scalar stride", "workspace bound", "capacity branch", "zero count", "conversion loop",
             "digit load", "scan branch", "clear store", "bucket bound", "bucket shift", "bucket branch",
             "point stride", "infinity")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_fr_canonical",) + ("bls_g1_add",) * 5
    for profile in profiles:
        offsets = ((124, 276, 340, 384, 436, 492) if profile.startswith("arm64") else
                   (122, 268, 326, 368, 416, 464) if profile == "riscv64" else
                   (129, 317, 393, 449, 507, 571))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.G1Lincomb.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.G1Lincomb.ARM64.referenceWithFPCR",
            "Crypto.Kzg.G1Lincomb.ARM64.pairedWithFPCR",
        ],
    }


def kzg_g1_fft_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("stage count", "stage exit", "pair mask", "point index", "root index", "root stride",
             "point stride", "copy store", "copy loop", "pair loop", "stage loop", "status", "entry stride")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_bit_reversal", "kzg_fr_canonical", "bls_g1_mul", "bls_g1_neg", "bls_g1_add", "bls_g1_add")
    for profile in profiles:
        offsets = ((52, 104, 132, 144, 160, 176) if profile.startswith("arm64") else
                   (44, 108, 118, 126, 136, 146) if profile == "riscv64" else
                   (33, 131, 154, 172, 194, 216))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.G1Fft.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.G1Fft.ARM64.referenceWithFPCR",
            "Crypto.Kzg.G1Fft.ARM64.pairedWithFPCR",
        ],
    }


def kzg_fft_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("stage count", "stage exit", "block index", "pair offset", "root index", "root direction",
             "inverse mask", "pair loop", "stage loop", "scale branch", "half scale", "scale loop", "entry stride")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("bit_reversal", "fr_mul", "fr_sub", "fr_add", "fr_add", "fr_mul")
    for profile in profiles:
        offsets = ((52, 148, 164, 180, 276, 296) if profile.startswith("arm64") else
                   (48, 132, 150, 164, 250, 266) if profile == "riscv64" else
                   (33, 174, 193, 212, 357, 384))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.Fft.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.Fft.ARM64.referenceWithFPCR",
            "Crypto.Kzg.Fft.ARM64.pairedWithFPCR",
        ],
    }


def kzg_fk20_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("shift limit", "shift branch", "padding start", "padding limit", "padding branch",
             "proof limit", "proof branch", "Montgomery one", "root order", "point count", "point stride")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("kzg_extended_cells", "kzg_g1_lincomb", "kzg_roots_of_unity", "kzg_g1_fft",
             "kzg_bit_reversal", "bls_g1_compress")
    for profile in profiles:
        offsets = ((64, 152, 296, 316, 332, 356) if profile.startswith("arm64") else
                   (50, 140, 288, 314, 336, 362) if profile == "riscv64" else
                   (46, 155, 387, 415, 442, 472))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_{name} at {site} mutation")
            mutations.append(f"PASS rejected {profile} crypto_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.Fk20.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.Fk20.ARM64.referenceWithFPCR",
            "Crypto.Kzg.Fk20.ARM64.execution_framed",
        ],
    }


def kzg_proof_impl_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("evaluation capacity", "shift stride", "subtraction limit", "subtraction branch",
             "denominator offset", "domain branch", "quotient capacity", "quotient jump",
             "quotient limit", "quotient branch", "combination count", "inverse count")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("evaluate", "domain", "fr_sub", "fr_sub", "batch_inverse", "quotient_in_domain", "fr_mul", "g1_lincomb")
    for profile in profiles:
        offsets = ((76, 84, 108, 128, 156, 248, 276, 352) if profile.startswith("arm64") else
                   (60, 66, 92, 112, 148, 226, 262, 326) if profile == "riscv64" else
                   (55, 63, 100, 129, 175, 283, 322, 413))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.ProofImpl.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.ProofImpl.ARM64.referenceWithFPCR",
            "Crypto.Kzg.ProofImpl.ARM64.pairedWithFPCR",
        ],
    }


def kzg_evaluate_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("match branch", "matched result", "search limit", "search branch",
             "factor limit", "factor branch", "sum limit", "sum branch",
             "accumulator store", "exponent", "inverse width", "inverse count")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("domain", "fr_sub", "batch_inverse", "fr_mul", "fr_mul", "fr_add", "fr_pow", "fr_sub", "fr_mul", "fr_mul")
    for profile in profiles:
        offsets = ((60, 200, 228, 260, 276, 292, 356, 372, 388, 416) if profile.startswith("arm64") else
                   (54, 146, 170, 204, 218, 228, 280, 290, 300, 322) if profile == "riscv64" else
                   (43, 284, 325, 395, 422, 439, 554, 571, 588, 636))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.Evaluate.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.Evaluate.ARM64.referenceWithFPCR",
            "Crypto.Kzg.Evaluate.ARM64.pairedWithFPCR",
        ],
    }


def kzg_quotient_in_domain_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("factor limit", "factor branch", "sum limit", "sum branch", "result store", "inverse count")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    calls = ("domain", "fr_sub", "fr_mul", "batch_inverse", "fr_sub", "fr_mul", "fr_mul", "fr_add")
    for profile in profiles:
        offsets = ((64, 84, 100, 128, 164, 180, 196, 212) if profile.startswith("arm64") else
                   (56, 72, 86, 110, 148, 158, 172, 182) if profile == "riscv64" else
                   (39, 73, 98, 143, 193, 219, 250, 267))
        for name, site in zip(calls, offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} at {site} mutation")
        for name in dict.fromkeys(calls):
            mutations.append(f"PASS rejected {profile} crypto_kzg_{name} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.QuotientInDomain.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.QuotientInDomain.ARM64.referenceWithFPCR",
            "Crypto.Kzg.QuotientInDomain.ARM64.pairedWithFPCR",
        ],
    }


def kzg_batch_inverse_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("loop limit", "prefix store", "forward zero", "backward zero", "result store")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    for profile in profiles:
        offsets = ((160, 196, 284, 316) if profile.startswith("arm64") else
                   (150, 178, 254, 288) if profile == "riscv64" else (153, 215, 295, 346))
        for name, site in zip(("mul", "inverse", "mul", "mul"), offsets, strict=True):
            mutations.append(f"PASS rejected {profile} crypto_kzg_fr_{name} at {site} mutation")
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.Kzg.BatchInverse.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.Kzg.BatchInverse.ARM64.referenceWithFPCR",
            "Crypto.Kzg.BatchInverse.ARM64.pairedWithFPCR",
        ],
    }


def bls_key_cache_fill_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("overflow branch", "cache hit", "invalid key", "crypto_bls_key_validate_point")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "riscv64_serial_replayed": "Crypto.BlsKeyCacheFill.RISCV64.serial",
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.BlsKeyCacheFill.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.BlsKeyCacheFill.ARM64.referenceWithFPCR",
            "Crypto.BlsKeyCacheFill.ARM64.pairedWithFPCR",
        ],
    }


def bls_eth_aggregate_pubkeys_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("status branch", "success status", "crypto_bls_aggregate_keys", "crypto_bls_g1_compress")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "riscv64_serial_replayed": "Crypto.BlsEthAggregatePubkeys.RISCV64.serial",
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.BlsEthAggregatePubkeys.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.BlsEthAggregatePubkeys.ARM64.referenceWithFPCR",
            "Crypto.BlsEthAggregatePubkeys.ARM64.pairedWithFPCR",
        ],
    }


def bls_aggregate_keys_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("empty branch", "validation branch", "Montgomery one",
             "crypto_bls_key_validate_point", "crypto_bls_g1_add_affine")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "riscv64_serial_replayed": "Crypto.BlsAggregateKeys.RISCV64.serial",
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.BlsAggregateKeys.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.BlsAggregateKeys.ARM64.referenceWithFPCR",
            "Crypto.BlsAggregateKeys.ARM64.pairedWithFPCR",
        ],
    }


def bls_sk_to_pk_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ("validation branch", "generator x", "generator y", "Montgomery one",
             "crypto_bls_secret_key", "crypto_bls_g1_mul", "crypto_bls_g1_compress")
    mutations = [f"PASS rejected {profile} {case} mutation" for profile in profiles for case in cases]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(mutations),
        "arm64_fpcr_replayed": [
            "Crypto.BlsSkToPk.ARM64.FramedSchedule.preservesFPCR",
            "Crypto.BlsSkToPk.ARM64.referenceWithFPCR",
            "Crypto.BlsSkToPk.ARM64.pairedWithFPCR",
        ],
    }


def bls_iso_map_g2_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ([f"{i}-call" for i in range(35)] +
             ["crypto_bls_fp2_" + name for name in ("square", "mul", "add", "sub", "inverse")] +
             [f"coefficient-{i}" for i in range(26)] +
             [f"{i}-{kind}" for i in range(2) for kind in ("target", "argument")])
    mutations = ["wrong-return-fetch-suffix"] + [
        f"wrong-{profile}-{case}"
        for profile in ("arm64", "x86_64", "x86_64-sha", "riscv64") for case in cases]
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsIsoMapG2.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_swu_g_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    cases = ([f"{i}-call" for i in range(5)] +
             ["crypto_bls_fp2_mul", "crypto_bls_fp2_add"] +
             [f"coefficient-{i}" for i in range(4)] +
             [f"{i}-{kind}" for i in range(2) for kind in ("target", "argument")])
    mutations = ["wrong-return-fetch-suffix"] + [
        f"wrong-{profile}-{case}"
        for profile in ("arm64", "x86_64", "x86_64-sha", "riscv64") for case in cases]
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsSwuG.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_cyclotomic_pow_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-square-target", "wrong-mul-target", "wrong-mul-image",
                 "wrong-return-fetch-suffix", "wrong-square-image", "wrong-one") + tuple(
        f"wrong-{isa}-{site}-{field}"
        for isa in ("arm64", "x86_64", "riscv64") for site in range(5) for field in ("target", "argument"))
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12CyclotomicPow.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_frobenius_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-negate-target", "wrong-mul-target", "wrong-mul-image",
                 "wrong-return-fetch-suffix", "wrong-powers", "wrong-position") + tuple(
        f"wrong-{isa}-{site}-{field}"
        for isa in ("arm64", "x86_64", "riscv64") for site in range(5) for field in ("target", "argument"))
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12Frobenius.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp12_square_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-product-target", "wrong-return-fetch-suffix", "wrong-add-target",
                 "wrong-mul-image", "wrong-parent-target", "wrong-parent-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp12Square.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp6_mul_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    mutations = ("wrong-mul-target", "wrong-return-fetch-suffix", "wrong-nonresidue-target",
                 "wrong-mul-image", "wrong-parent-target", "wrong-parent-argument")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(f"PASS rejected {name} mutation" for name in mutations),
        "arm64_fpcr_replayed": ["Crypto.BlsFp6MulStandard.ARM64.FramedSchedule.preservesFPCR"],
    }


def bls_fp2_mul_test_evidence(output):
    return profile_test_evidence(output, "bls-fp2-mul", bls_fp2_mul_checks(), direct_count=1360)


def bls_fp2_square_test_evidence(output):
    return profile_test_evidence(output, "bls-fp2-square", bls_fp2_square_checks())


def profile_test_evidence(output, stem, checks, *, direct_count=100):
    for kind in ("statement", "vectors"):
        if (output / f"{stem}-{kind}.log").read_bytes():
            raise ValueError(f"{stem} {kind} log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    framing = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
    replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / f"{stem}-fpcr-kernel.log").read_text(), re.M)
    if framing != checks["arm64_fpcr_replayed"] or replayed != framing:
        raise ValueError(f"{stem} arbitrary FPCR replay differs")
    direct = [f"{profile}: {direct_count} direct ABI vectors passed" for profile in checks["native_profiles"]]
    if (output / f"{stem}-direct.log").read_text().splitlines() != direct:
        raise ValueError(f"{stem} direct ABI evidence differs")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    headings = checks["native_profiles"]
    if [line for line in lines if line.startswith("linux-")] != headings:
        raise ValueError(f"{stem} production profiles differ")
    for index, heading in enumerate(headings):
        stop = lines.index(headings[index + 1]) if index + 1 < len(headings) else len(lines)
        cases = lines[lines.index(heading) + 1:stop]
        if stem in {"p256-point-load", "p256-ecdh"}:
            totals = {"cavp": 48, "ecdh-cavp": 25, "ecdh-generated": 392, "ecdh-wycheproof": 346,
                      "generated": 1102, "rfc5903": 4, "rfc6979": 5, "wycheproof": 241}
            required = [f"PASS p256-{suite}.bin: {count} cases" for suite, count in totals.items()]
        elif stem in {"kzg-batch-inverse", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain"}:
            required = ["PASS kzg-official.bin: 303 cases", "PASS kzg-generated.bin: 9 cases"]
        else:
            required = ["PASS bls-generated.bin: 391 cases", "PASS bls-official.bin: 130 cases"]
        if (any(cases.count(line) != 1 for line in required) or
                any(line.startswith(("FAIL", "SKIP")) for line in cases)):
            raise ValueError(f"{stem} production evidence differs for {heading}")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError(f"{stem} linked mutation evidence differs")
    return checks


KZG_SHIFT_VALS_BRIDGE = (
    ("Reference.KzgShiftVals", "Crypto.Kzg.ShiftVals.reference_from_residues"),
    ("Proofs.KzgShiftVals.ARMEqual", "Crypto.Kzg.ShiftVals.ARM64.kzg_shift_vals.fpcr_preserved"),
)


def validate_kzg_shift_vals_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_shift_vals_equal"]
    claims = {name: {"profile": detail["abi"], "theorems": detail["theorems"]}
              for name, detail in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgShiftVals.lean":
        raise ValueError("KZG shift values proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["upstream_auxiliary"], ref["upstream_file"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Kzg.shiftVals", "EthLib.Cryptography.Kzg.shiftValsAux",
            "EthLib/Cryptography/Kzg/Fft.lean", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG shift values EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG shift values Sail fetch suffix differs")


def kzg_shift_vals_checks():
    profiles = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
    parts = ("count load", "both FrMul call targets", "all three production caller argument setups")
    return {
        "native_profiles": [f"linux-{profile}" for profile in profiles],
        "linked_mutations": sorted(
            [f"PASS {profile} {part}" for profile in profiles for part in parts] +
            ["PASS riscv64 Sail fetch suffix"]),
        "ethlib_and_fpcr_kernel": [name for _, name in KZG_SHIFT_VALS_BRIDGE],
    }


def kzg_shift_vals_test_evidence(root, build, output, artifacts):
    from check_kzg_fr_mul_linked_images import check as check_fr_mul
    stem = "kzg-shift-vals"
    checks = kzg_shift_vals_checks()
    for kind in ("typed", "vectors"):
        if (output / f"{stem}-{kind}.log").read_bytes():
            raise ValueError(f"KZG shift values {kind} log differs")
    for kind, expected in (
        ("artifacts", artifacts), ("fr-mul-neighbor", check_fr_mul(build, "llvm-nm", root))
    ):
        if json.loads((output / f"{stem}-{kind}.json").read_bytes()) != json.loads(raw_json(expected)):
            raise ValueError(f"KZG shift values {kind} differs from the linked build")
    names = checks["ethlib_and_fpcr_kernel"]
    validate_kzg_shift_vals_bridge_audit((output / f"{stem}-bridge-axioms.log").read_text())
    header = "Replaying 1 audited declarations and their dependencies in a fresh kernel"
    if (output / f"{stem}-bridge-kernel.log").read_text().splitlines() != [
            line for name in names for line in (header, f"KERNEL PASS {name}")]:
        raise ValueError("KZG shift values EthLib or FPCR fresh kernel differs")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("KZG shift values linked mutations differ")
    profiles = checks["native_profiles"]
    direct = "PASS 78 direct KZG shift vectors, page guards and ABI"
    if (output / f"{stem}-direct.log").read_text().splitlines() != [
            line for profile in profiles for line in (profile, direct)]:
        raise ValueError("KZG shift values direct profiles differ")
    lines = (output / f"{stem}-production.log").read_text().splitlines()
    if [line for line in lines if line.startswith("linux-")] != profiles:
        raise ValueError("KZG shift values production profiles differ")
    for index, profile in enumerate(profiles):
        stop = lines.index(profiles[index + 1]) if index + 1 < len(profiles) else len(lines)
        run = lines[lines.index(profile) + 1:stop]
        expected = ("PASS kzg-official.bin: 303 cases", "PASS kzg-generated.bin: 9 cases")
        callers = ("crypto_kzg_compute_cells", "crypto_kzg_compute_cells_and_kzg_proofs",
                   "crypto_kzg_recover_cells_and_kzg_proofs")
        if (not all(marker in run for marker in expected) or
                any(f"PASS abi {name}: kept registers, stack pointer and flags" not in run for name in callers) or
                any(not any(line.startswith(f"PASS stack {name}: ") for line in run) for name in callers) or
                any(line.startswith(("FAIL", "SKIP")) for line in run)):
            raise ValueError(f"KZG shift values production evidence differs for {profile}")
    return checks


def validate_kzg_shift_vals_bridge_audit(audit):
    found = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if ([name for name, _ in found] != [name for _, name in KZG_SHIFT_VALS_BRIDGE] or
            any(not set(axioms.split(", ")) <= allowed for _, axioms in found)):
        raise ValueError("KZG shift values EthLib or FPCR axiom audit differs")


KZG_CELL_INDICES_BRIDGE = tuple(
    f"Crypto.Reference.KzgCellIndices.{name}" for name in
    ("check_number_upstream", "upstream_batch_rejects", "upstream_challenge_rejects",
     "upstream_recovery_rejects")
)
KZG_CELL_INDICES_PROFILES = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")
KZG_CELL_INDICES_MUTATIONS = ("count load", "index scan", "caller pointer setup", "caller target")


def validate_kzg_cell_indices_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_cell_indices_equal"]
    claims = {name: {"profile": target["abi"], "theorems": target["theorems"]}
              for name, target in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgCellIndices.lean":
        raise ValueError("KZG cell-index proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Kzg.verifyCellKzgProofBatch", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG cell-index EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("KZG cell-index Sail fetch suffix differs")


def kzg_cell_indices_checks():
    mutations = [f"PASS rejected {profile} {part} mutation"
                 for profile in KZG_CELL_INDICES_PROFILES for part in KZG_CELL_INDICES_MUTATIONS]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {"native_profiles": [f"linux-{profile}" for profile in KZG_CELL_INDICES_PROFILES],
            "linked_mutations": sorted(mutations), "ethlib_bridge_theorems": list(KZG_CELL_INDICES_BRIDGE),
            "ethlib_bridge_kernel_replay": "fresh kernel; successful exit"}


def kzg_cell_indices_test_evidence(output, artifacts):
    stem = "kzg-cell-indices"
    checks = kzg_cell_indices_checks()
    if (output / f"{stem}-typed.log").read_bytes():
        raise ValueError("KZG cell-index typed statement validation log differs")
    if (output / f"{stem}-vectors.log").read_text() != "KZG cell-index reference vectors passed\n":
        raise ValueError("KZG cell-index reference vectors differ")
    if json.loads((output / f"{stem}-artifacts.json").read_bytes()) != json.loads(raw_json(artifacts)):
        raise ValueError("KZG cell-index artifact report differs from the linked build")
    audit = (output / f"{stem}-bridge-axioms.log").read_text().splitlines()
    names = []
    for line in audit:
        match = re.fullmatch(r"AXIOMS PASS ([\w.]+): \[(.*)\]", line)
        if match is None or not set(match[2].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError("KZG cell-index EthLib bridge axiom audit differs")
        names.append(match[1])
    if sorted(names) != list(KZG_CELL_INDICES_BRIDGE):
        raise ValueError("KZG cell-index EthLib bridge theorem set differs")
    kernel = (output / f"{stem}-bridge-kernel.log").read_text().splitlines()
    if kernel != ["Replaying 4 audited declarations and their dependencies in a fresh kernel",
                  *(f"KERNEL PASS {name}" for name in KZG_CELL_INDICES_BRIDGE)]:
        raise ValueError("KZG cell-index EthLib bridge fresh kernel differs")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("KZG cell-index linked mutations differ")
    direct = "PASS 2067 direct KZG cell-index vectors, page guards and ABI"
    heads = checks["native_profiles"]
    if (output / f"{stem}-direct.log").read_text().splitlines() != [
            line for profile in heads for line in (profile, direct)]:
        raise ValueError("KZG cell-index direct profiles differ")
    production = (output / f"{stem}-production.log").read_text().splitlines()
    if [line for line in production if line.startswith("linux-")] != heads:
        raise ValueError("KZG cell-index production profiles differ")
    for index, head in enumerate(heads):
        next_head = production.index(heads[index + 1]) if index + 1 < len(heads) else len(production)
        lines = production[production.index(head) + 1:next_head]
        callers = ("crypto_kzg_verify_cell_kzg_proof_batch", "crypto_kzg_recover_cells_and_kzg_proofs",
                   "crypto_kzg_compute_verify_cell_kzg_proof_batch_challenge")
        if ("PASS kzg-official.bin: 303 cases" not in lines or "PASS kzg-generated.bin: 9 cases" not in lines or
                any(f"PASS abi {name}: kept registers, stack pointer and flags" not in lines for name in callers) or
                any(not any(line.startswith(f"PASS stack {name}: ") for line in lines) for name in callers) or
                any(line.startswith(("FAIL", "SKIP")) for line in lines)):
            raise ValueError(f"invalid KZG cell-index production receipt for {head}")
    return checks


def validate_kzg_validate_g1_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_validate_g1_equal"]
    claims = {name: {"profile": target["abi"], "theorems": target["theorems"]}
              for name, target in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgValidateG1.lean":
        raise ValueError("KZG G1 validation proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Kzg.validateKzgG1Point", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("KZG G1 validation EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("KZG G1 validation Sail fetch suffix differs")


KZG_VALIDATE_G1_NATIVE_PROFILES = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")


def kzg_validate_g1_checks(root):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_validate_g1_equal"]
    profiles = KZG_VALIDATE_G1_NATIVE_PROFILES
    mutations = [f"PASS rejected {profile} {part} mutation" for profile in profiles
                 for part in ("infinity dispatch", "Montgomery one", "point call")]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {"native_profiles": [f"linux-{profile}" for profile in profiles],
            "linked_mutations": sorted(mutations), "arm64_fpcr_replayed": sorted(scope["arm64_fpcr"])}


def kzg_validate_g1_test_evidence(root, output):
    checks = kzg_validate_g1_checks(root)
    stem = "kzg-validate-g1"
    expected_fpcr = checks["arm64_fpcr_replayed"]
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("KZG G1 validation typed statement validation log differs")
    if (output / f"{stem}-reference-vectors.log").read_text() != (
            "PASS 132 independent KZG G1 validator reference vectors\n"):
        raise ValueError("KZG G1 reference vector validation log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"FPCR FRAME PASS ([\w.]+):", audit)
    fresh_frames = re.findall(r"^KERNEL PASS ([\w.]+)$",
                              (output / f"{stem}-fpcr-kernel.log").read_text(), re.M)
    if sorted(frames) != sorted(expected_fpcr) or sorted(fresh_frames) != sorted(expected_fpcr):
        raise ValueError("KZG G1 validation requires arbitrary FPCR audits and fresh kernel checks")
    profiles = KZG_VALIDATE_G1_NATIVE_PROFILES
    direct = "PASS 264 direct cases, memory, ABI and stack bound"
    expected_direct = [line for profile in profiles for line in (f"linux-{profile}", direct)]
    if (output / f"{stem}-direct.log").read_text().splitlines() != expected_direct:
        raise ValueError("KZG G1 validation direct profiles differ")
    production = (output / f"{stem}-production.log").read_text().splitlines()
    heads = checks["native_profiles"]
    if [line for line in production if line.startswith("linux-")] != heads:
        raise ValueError("KZG G1 validation production profiles differ")
    for index, head in enumerate(heads):
        next_head = production.index(heads[index+1]) if index+1 < len(heads) else len(production)
        lines = production[production.index(head)+1:next_head]
        if ("PASS bls-official.bin: 130 cases" not in lines or
                "PASS bls-generated.bin: 391 cases" not in lines or
                "PASS kzg-official.bin: 303 cases" not in lines or
                "PASS kzg-generated.bin: 9 cases" not in lines or
                "PASS abi crypto_kzg_verify_kzg_proof: kept registers, stack pointer and flags" not in lines or
                not any(line.startswith("PASS stack crypto_kzg_verify_kzg_proof: ") for line in lines) or
                any(line.startswith(("FAIL", "SKIP")) for line in lines)):
            raise ValueError(f"invalid KZG G1 validation production receipt for {head}")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("KZG G1 validation linked mutations differ")
    return checks


def validate_bls_key_validate_point_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_key_validate_point_equal"]
    claims = {name: {"profile": target["abi"], "theorems": target["theorems"]}
              for name, target in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsKeyValidatePoint.lean":
        raise ValueError("BLS key validation proof scope differs")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.G1.keyValidatePoint", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS key validation EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
        raise ValueError("BLS key validation Sail fetch suffix differs")


BLS_KEY_VALIDATE_POINT_NATIVE_PROFILES = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")


def bls_key_validate_point_checks(root):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_key_validate_point_equal"]
    profiles = BLS_KEY_VALIDATE_POINT_NATIVE_PROFILES
    mutations = [f"PASS rejected {profile} {part} mutation" for profile in profiles
                 for part in ("infinity gate", "parser call", "subgroup call")]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {"native_profiles": [f"linux-{profile}" for profile in profiles],
            "linked_mutations": sorted(mutations), "arm64_fpcr_replayed": sorted(scope["arm64_fpcr"])}


def bls_key_validate_point_test_evidence(root, output):
    checks = bls_key_validate_point_checks(root)
    stem = "bls-key-validate-point"
    expected_fpcr = checks["arm64_fpcr_replayed"]
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("BLS key validation typed statement validation log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"FPCR FRAME PASS ([\w.]+):", audit)
    fresh_frames = re.findall(r"^KERNEL PASS ([\w.]+)$",
                              (output / f"{stem}-fpcr-kernel.log").read_text(), re.M)
    if sorted(frames) != sorted(expected_fpcr) or sorted(fresh_frames) != sorted(expected_fpcr):
        raise ValueError("BLS key validation requires arbitrary FPCR audits and fresh kernel checks")
    profiles = BLS_KEY_VALIDATE_POINT_NATIVE_PROFILES
    direct = "PASS 62 direct cases, memory, ABI and stack bound"
    expected_direct = [line for profile in profiles for line in (f"linux-{profile}", direct)]
    if (output / f"{stem}-direct.log").read_text().splitlines() != expected_direct:
        raise ValueError("BLS key validation direct profiles differ")
    production = (output / f"{stem}-production.log").read_text().splitlines()
    heads = checks["native_profiles"]
    if [line for line in production if line.startswith("linux-")] != heads:
        raise ValueError("BLS key validation production profiles differ")
    for index, head in enumerate(heads):
        next_head = production.index(heads[index+1]) if index+1 < len(heads) else len(production)
        lines = production[production.index(head)+1:next_head]
        if ("PASS bls-official.bin: 130 cases" not in lines or
                "PASS bls-generated.bin: 391 cases" not in lines or
                "PASS abi crypto_bls_key_validate: kept registers, stack pointer and flags" not in lines or
                not any(line.startswith("PASS stack crypto_bls_key_validate: ") for line in lines) or
                any(line.startswith(("FAIL", "SKIP")) for line in lines)):
            raise ValueError(f"invalid BLS key validation production receipt for {head}")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("BLS key validation linked mutations differ")
    return checks


def validate_bls_key_validate_requirements(root, proof):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_key_validate_equal"]
    claims = {name: {"profile": target["abi"], "theorems": target["theorems"]}
              for name, target in scope["targets"].items()}
    if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsKeyValidate.lean":
        raise ValueError("BLS key validation proof scope differs")
    text = (root / proof.documentation).read_text()
    section = text.split("## Function `crypto_bls_key_validate`", 1)[1].split("\n## ", 1)[0]
    if any(section.count(f"### {heading}\n") != 1
           for heading in ("Caller must", "Function does", "Function never", "Proofs", "ABI")):
        raise ValueError("BLS key validation public contract is incomplete")
    ref = scope["reference"]
    if (ref["upstream_entry"], ref["ethlib_commit"]) != (
            "EthLib.Cryptography.Bls.G1.keyValidate", "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
        raise ValueError("BLS key validation EthLib reference differs")
    if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
        raise ValueError("BLS key validation Sail fetch suffix differs")


BLS_KEY_VALIDATE_NATIVE_PROFILES = ("x86_64", "x86_64-sha", "arm64", "arm64-sha", "riscv64")


BLS_FP2_MUL_FP_MUTATIONS = {
    "wrong-child": "unexpected scalar calls",
    "wrong-fetch-suffix": "unexpected wrapper return fetch suffix",
    "wrong-miller-double-arguments": "wrong crypto_bls_miller_double arguments",
}


def bls_fp2_mul_fp_checks():
    return {
        "native_profiles": [f"linux-{profile}" for profile in BLS_KEY_VALIDATE_NATIVE_PROFILES],
        "direct_vectors_per_profile": 297,
        "production_vectors_per_profile": {"bls-generated.bin": 391, "bls-official.bin": 130},
        "linked_mutations": sorted(BLS_FP2_MUL_FP_MUTATIONS),
    }


BLS_FP6_MUTATIONS = {
    "wrong-fp2-target": "wrong Fp2 target",
    "wrong-return-fetch-suffix": "unexpected compressed-return fetch suffix",
    "wrong-square-result-argument": "wrong crypto_bls_fp12_square arguments",
}


def bls_fp6_checks():
    return {
        "native_profiles": [f"linux-{profile}" for profile in BLS_KEY_VALIDATE_NATIVE_PROFILES],
        "direct_vectors_per_profile": 144,
        "production_vectors_per_profile": {"bls-generated.bin": 391, "bls-official.bin": 130},
        "linked_mutations": sorted(BLS_FP6_MUTATIONS),
    }


def check_bls_extension_test_evidence(output, stem, checks, failures):
    for suffix in ("statement", "vectors"):
        if (output / f"{stem}-{suffix}.log").read_bytes():
            raise ValueError(f"{stem} {suffix} validation differs")
    profiles = checks["native_profiles"]
    direct = [f"{profile}: {checks['direct_vectors_per_profile']} direct ABI vectors passed"
              for profile in profiles]
    if (output / f"{stem}-direct.log").read_text().splitlines() != direct:
        raise ValueError(f"{stem} direct profiles differ")
    production = (output / f"{stem}-production.log").read_text().splitlines()
    if [line for line in production if line.startswith("linux-")] != profiles:
        raise ValueError(f"{stem} production profiles differ")
    required = {f"PASS {name}: {n} cases" for name, n in checks["production_vectors_per_profile"].items()}
    boundaries = [production.index(profile) for profile in profiles] + [len(production)]
    for profile, start, end in zip(profiles, boundaries, boundaries[1:]):
        events = production[start + 1:end]
        if not required <= set(events) or any(event.startswith(("FAIL", "SKIP")) for event in events):
            raise ValueError(f"{stem} production validation differs for {profile}")
    mutations = (output / f"{stem}-mutations.log").read_text().splitlines()
    if len(mutations) != len(failures) or any(
            not any(line.startswith(f"{name} rejected: ") and detail in line for line in mutations)
            for name, detail in failures.items()):
        raise ValueError(f"{stem} mutation validation differs")
    return checks


def bls_fp2_mul_fp_test_evidence(output):
    return check_bls_extension_test_evidence(
        output, "bls-fp2-mul-fp", bls_fp2_mul_fp_checks(), BLS_FP2_MUL_FP_MUTATIONS
    )


def bls_fp6_test_evidence(output, proof):
    return check_bls_extension_test_evidence(
        output, proof.name, bls_fp6_checks(), BLS_FP6_MUTATIONS
    )


def bls_key_validate_checks(root):
    scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_key_validate_equal"]
    profiles = BLS_KEY_VALIDATE_NATIVE_PROFILES
    mutations = [f"PASS rejected {profile} {part} mutation" for profile in profiles
                 for part in ("Boolean result", "point call")]
    mutations.append("PASS rejected riscv64 Sail fetch suffix mutation")
    return {"native_profiles": [f"linux-{profile}" for profile in profiles],
            "linked_mutations": sorted(mutations), "arm64_fpcr_replayed": sorted(scope["arm64_fpcr"])}


def bls_key_validate_test_evidence(root, output):
    checks = bls_key_validate_checks(root)
    stem = "bls-key-validate"
    expected_fpcr = checks["arm64_fpcr_replayed"]
    if (output / f"{stem}-statement.log").read_bytes():
        raise ValueError("BLS key validation typed statement validation log differs")
    audit = (output / f"{stem}-axioms.log").read_text()
    frames = re.findall(r"FPCR FRAME PASS ([\w.]+):", audit)
    fresh_frames = re.findall(r"^KERNEL PASS ([\w.]+)$",
                              (output / f"{stem}-fpcr-kernel.log").read_text(), re.M)
    if sorted(frames) != sorted(expected_fpcr) or sorted(fresh_frames) != sorted(expected_fpcr):
        raise ValueError("BLS key validation requires arbitrary FPCR audits and fresh kernel checks")
    profiles = BLS_KEY_VALIDATE_NATIVE_PROFILES
    direct = "PASS 62 direct cases, memory, ABI and stack bound"
    expected_direct = [line for profile in profiles for line in (f"linux-{profile}", direct)]
    if (output / f"{stem}-direct.log").read_text().splitlines() != expected_direct:
        raise ValueError("BLS key validation direct profiles differ")
    production = (output / f"{stem}-production.log").read_text().splitlines()
    heads = checks["native_profiles"]
    if [line for line in production if line.startswith("linux-")] != heads:
        raise ValueError("BLS key validation production profiles differ")
    for index, head in enumerate(heads):
        next_head = production.index(heads[index+1]) if index+1 < len(heads) else len(production)
        lines = production[production.index(head)+1:next_head]
        if ("PASS bls-official.bin: 130 cases" not in lines or
                "PASS bls-generated.bin: 391 cases" not in lines or
                "PASS abi crypto_bls_key_validate: kept registers, stack pointer and flags" not in lines or
                not any(line.startswith("PASS stack crypto_bls_key_validate: ") for line in lines) or
                any(line.startswith(("FAIL", "SKIP")) for line in lines)):
            raise ValueError(f"invalid BLS key validation production receipt for {head}")
    if sorted((output / f"{stem}-mutations.log").read_text().splitlines()) != checks["linked_mutations"]:
        raise ValueError("BLS key validation linked mutations differ")
    serial = "Crypto.BlsKeyValidate.RISCV64.serial"
    serial_log = (output / f"{stem}-serial-kernel.log").read_text().splitlines()
    if f"SERIAL FRAME PASS {serial}:" not in audit or serial_log != [
            "Replaying 1 audited declarations and their dependencies in a fresh kernel", f"KERNEL PASS {serial}"]:
        raise ValueError("BLS key validation requires a fresh RV64 serial frame proof")
    return checks


def manifest(root, proof=HMAC):
    if isinstance(proof, (Fp2CompatProof, KzgBatchProof)):
        proof.check_scope(root)
    if proof.name in {"p256-sign", "p256-verify"}:
        from p256_sign_evidence import registration
        registration(root, proof)
    if proof in (SECP256K1_SIGN, SECP256K1_VERIFY):
        from secp256k1_sign_evidence import registration
        registration(root, proof)
    if proof.name == "poly1305-emit":
        from poly1305_emit_evidence import registration
        registration(root, proof.claims)
    if proof.name == "poly1305":
        from poly1305_mac_evidence import registration
        registration(root, proof.claims)

    if proof.name == "chacha20-aead-encrypt":
        from chacha20_aead_encrypt_evidence import registration
        registration(root, proof.claims)
    if proof.name == "chacha20-aead-decrypt":
        from chacha20_aead_decrypt_evidence import registration
        registration(root, proof.claims)
    if proof.name == "chacha20-xor":
        from chacha20_xor_evidence import registration
        registration(root, proof.claims)
    if proof.name == "chacha20-block":
        from chacha20_block_evidence import registration
        registration(root, proof.claims)
    if proof.name == "poly1305-blocks":
        from poly1305_blocks_evidence import registration
        registration(root, proof.claims)
    if proof.name == "poly1305-init":
        from poly1305_init_evidence import registration
        registration(root, proof.claims)
    if proof.name == "bls-g1-affine":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g1_affine_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG1AffineStandard.lean":
            raise ValueError("G1 affine registration differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"]) != (
                "EthLib.Cryptography.Bls.G1.toAffine", "EthLib/Cryptography/Bls/G1.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
            raise ValueError("G1 affine pinned EthLib reference differs")
    if proof.name == "bls-g2-compress":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_compress_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2CompressStandard.lean":
            raise ValueError("G2 compression registration differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G2.compress", "EthLib/Cryptography/Bls/Compress.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Compress.lean"):
            raise ValueError("G2 compression pinned EthLib reference differs")
    if proof.name == "bls-psi2":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_psi2_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsPsi2Standard.lean":
            raise ValueError("G2 psi2 registration differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.psi2", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsPsi2.lean"):
            raise ValueError("G2 psi2 pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("G2 psi2 pinned Sail fetch suffix differs")
    if proof.name == "bls-psi":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_psi_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsPsiStandard.lean":
            raise ValueError("G2 psi registration differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.psi", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsPsi.lean"):
            raise ValueError("G2 psi pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("G2 psi pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-in-subgroup":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_in_subgroup_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2InSubgroupStandard.lean":
            raise ValueError("G2 subgroup membership registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((10379046, 3488) if "arm64" in target else (23863002, 3488)
                               if "riscv64" in target else (11595677, 3616) if target.endswith("-sha") else (15888935, 3616))
                       for target in claims}:
            raise ValueError("G2 subgroup membership resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G2.inSubgroup", "EthLib/Cryptography/Bls/Compress.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2InSubgroup.lean"):
            raise ValueError("G2 subgroup membership pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("G2 subgroup membership pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-uncompress":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_uncompress_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2Uncompress.lean":
            raise ValueError("G2 uncompression registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((704614, 1824) if "arm64" in target else (3224931, 1936)
                               if "riscv64" in target else (1594051, 1736) if target.endswith("-sha") else (1595605, 1736))
                       for target in claims}:
            raise ValueError("G2 uncompression resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G2.uncompress", "EthLib/Cryptography/Bls/Compress.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Uncompress.lean"):
            raise ValueError("G2 uncompression pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "2571":
            raise ValueError("G2 uncompression pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-decode":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_decode_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2Decode.lean":
            raise ValueError("G2 decoding registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((11083725, 3888) if "arm64" in target else (27088192, 3904)
                               if "riscv64" in target else (13189901, 3984) if target.endswith("-sha") else (17484713, 3984))
                       for target in claims}:
            raise ValueError("G2 decoding resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Exports.decodeG2Export", "EthLib/Cryptography/Exports/Bls.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Decode.lean"):
            raise ValueError("G2 decoding pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "2971":
            raise ValueError("G2 decoding pinned Sail fetch suffix differs")
    if proof.name == "bls-clear-cofactor":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_clear_cofactor_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsClearCofactorStandard.lean":
            raise ValueError("G2 cofactor clearing registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((20855353, 2912) if "arm64" in target else (47950781, 2976)
                               if "riscv64" in target else (23298045, 2752) if target.endswith("-sha") else (31926519, 2752))
                       for target in claims}:
            raise ValueError("G2 cofactor clearing resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.clearCofactor", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsClearCofactor.lean"):
            raise ValueError("G2 cofactor clearing pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("G2 cofactor clearing pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-mul-neg-x":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_mul_neg_x_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2MulNegXStandard.lean":
            raise ValueError("G2 signed-parameter multiplication registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((10108995, 2816) if "arm64" in target else (23271364, 2864)
                               if "riscv64" in target else (11051498, 2688) if target.endswith("-sha") else (15326996, 2688))
                       for target in claims}:
            raise ValueError("G2 signed-parameter multiplication resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.mulNegX", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2MulNegX.lean"):
            raise ValueError("G2 signed-parameter multiplication pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "5971":
            raise ValueError("G2 signed-parameter multiplication pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-mul":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_mul_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2MulStandard.lean":
            raise ValueError("G2 scalar multiplication registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((10108866, 2720) if "arm64" in target else (23270969, 2752)
                               if "riscv64" in target else (11051258, 2624) if target.endswith("-sha") else (15326756, 2624))
                       for target in claims}:
            raise ValueError("G2 scalar multiplication resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G1.mulNat", "EthLib/Cryptography/Bls/G1.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Mul.lean"):
            raise ValueError("G2 scalar multiplication pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("G2 scalar multiplication pinned Sail fetch suffix differs")
    if proof.name == "bls-miller-double":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_miller_double_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsMillerDoubleStandard.lean":
            raise ValueError("Miller doubling registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((15874, 1248) if "arm64" in target else (35647, 1200)
                               if "riscv64" in target else (16711, 1152) if target.endswith("-sha") else (23593, 1152))
                       for target in claims}:
            raise ValueError("Miller doubling resource budgets differ")
        infinity = {target: detail["infinity_step_bound"] for target, detail in scope["targets"].items()}
        if infinity != {target: (10401 if "arm64" in target else 23448 if "riscv64" in target else
                                 11048 if target.endswith("-sha") else 15932) for target in claims}:
            raise ValueError("Miller doubling infinity budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.millerDouble", "EthLib/Cryptography/Bls/Pairing.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsMillerDouble.lean"):
            raise ValueError("Miller doubling pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("Miller doubling pinned Sail fetch suffix differs")
    if proof in (BLS_XMD, BLS_EXPAND_MESSAGE_XMD):
        public = proof is BLS_EXPAND_MESSAGE_XMD
        stem = proof.name.replace("-", "_")
        scope = json.loads((root / "lean/verification-scope.json").read_text())[stem + "_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != f"tests/runner/lean/Expected{proof.namespace}Standard.lean":
            raise ValueError("XMD registration differs")
        for target, detail in scope["targets"].items():
            stacks = (512, 608) if "arm64" in target else (592, 704) if "riscv64" in target else (592, 656)
            if detail["stack_bytes"] != stacks[public] or detail["step_bound"] != ("Request.bound" if public else "Plan.workerCost"):
                raise ValueError("XMD resource budgets differ")
        if scope["callees"] != (["crypto_bls_xmd"] if public else ["crypto_sha256"]):
            raise ValueError("XMD callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsXmd.lean"):
            raise ValueError("XMD pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != ("0100" if public else "1300"):
            raise ValueError("XMD pinned Sail fetch suffix differs")
    if proof.name == "bls-fast-verify":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fast_verify_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFastVerifyStandard.lean":
            raise ValueError("BLS fast verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "validation_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps", "wrapper_steps", "round_steps", "aggregate_steps",
                  "compression_steps", "resume_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((4256, 704636, 10379054, 8559325, 86, 6, 23, 227377351, 7, 2, 66509387, 8, 42, 8569071, 64, 232969, 0) if "arm64" in t
                           else (4384, 3224960, 23863011, 16645592, 247, 7, 31, 521987561, 15, 2, 164432722, 15, 42, 16664737, 255, 505396, 16) if "riscv64" in t
                           else (4032, 1594072, 11595685, 8269444, 206, 6, 21, 274208731, 8, 2, 79116982, 8, 42, 8278640, 139, 502570, 0) if t.endswith("-sha")
                           else (4032, 1595626, 15888943, 11691574, 206, 6, 21, 360595591, 8, 2, 108803932, 8, 42, 11704766, 139, 503902, 0)) for t in claims}:
            raise ValueError("BLS fast verification resource budgets differ")
        if any(d["step_bound"] != ("key_count * round_steps + aggregate_steps + ((parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + compression_steps + resume_steps) + wrapper_steps" if "riscv64" in target
                                     else "key_count * round_steps + aggregate_steps + compression_steps + (parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + wrapper_steps")
               for target, d in scope["targets"].items()):
            raise ValueError("BLS fast verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_aggregate_keys", "crypto_bls_g1_compress", "crypto_bls_core_verify"]:
            raise ValueError("BLS fast verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.fastAggregateVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsFastVerify.lean"):
            raise ValueError("BLS fast verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("BLS fast verification pinned Sail fetch suffix differs")
    if proof.name == "kzg-verify-blob-kzg-proof":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_verify_blob_kzg_proof_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgVerifyBlobKzgProofStandard.lean":
            raise ValueError("KZG blob verification registration differs")
        for target, detail in scope["targets"].items():
            expected = ((4048, "114164074 + Crypto.Kzg.Challenge.ARM64.Accelerated.budget") if "arm64" in target
                        else (4176, 263188181) if "riscv64" in target
                        else (3824, 133041134 if target.endswith("-sha") else 175576112))
            if (detail["stack_bytes"], detail["step_bound"]) != expected:
                raise ValueError(f"KZG blob verification budget differs for {target}")
        if scope["callees"] != ["crypto_kzg_validate_g1", "crypto_kzg_blob_to_poly", "crypto_kzg_challenge", "crypto_kzg_evaluate", "crypto_kzg_verify_impl"]:
            raise ValueError("KZG blob verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Kzg.verifyBlobKzgProof", "EthLib/Cryptography/Kzg/Core.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/KzgVerifyBlobKzgProof.lean"):
            raise ValueError("KZG blob verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "3571":
            raise ValueError("KZG blob verification pinned Sail fetch suffix differs")
    if proof.name == "kzg-verify-kzg-proof":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_verify_kzg_proof_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgVerifyKzgProofStandard.lean":
            raise ValueError("KZG proof verification registration differs")
        for target, detail in scope["targets"].items():
            expected = ((4048, 115061537) if "arm64" in target
                        else (4176, 262435300) if "riscv64" in target
                        else (3824, 127126613 if target.endswith("-sha") else 176505851))
            if (detail["stack_bytes"], detail["step_bound"]) != expected:
                raise ValueError(f"KZG proof verification budget differs for {target}")
        if scope["callees"] != ["crypto_kzg_validate_g1", "crypto_kzg_fr_from_bytes", "crypto_kzg_verify_impl"]:
            raise ValueError("KZG proof verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Kzg.verifyKzgProof", "EthLib/Cryptography/Kzg/Core.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/KzgVerifyKzgProof.lean"):
            raise ValueError("KZG proof verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("KZG proof verification pinned Sail fetch suffix differs")
    if proof.name == "kzg-verify-impl":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_verify_impl_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgVerifyImplStandard.lean":
            raise ValueError("KZG verifier registration differs")
        for target, detail in scope["targets"].items():
            expected = ((3952, 80822930) if "arm64" in target
                        else (4064, 195849860) if "riscv64" in target
                        else (3760, 94047158 if target.endswith("-sha") else 129737876))
            if (detail["stack_bytes"], detail["step_bound"]) != expected:
                raise ValueError(f"KZG verifier budget differs for {target}")
        if scope["callees"] != ["crypto_kzg_fr_neg", "crypto_kzg_fr_canonical", "crypto_bls_g1_mul", "crypto_bls_g1_add", "crypto_bls_fp2_neg", "crypto_bls_g2_mul", "crypto_bls_g2_add", "crypto_bls_pairing_check"]:
            raise ValueError("KZG verifier callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Kzg.verifyKzgProofWith", "EthLib/Cryptography/Kzg/Core.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/KzgVerifyImpl.lean"):
            raise ValueError("KZG verifier pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "5971":
            raise ValueError("KZG verifier pinned Sail fetch suffix differs")
    if proof.name == "kzg-trusted-setup-of-bytes":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["kzg_trusted_setup_of_bytes_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedKzgTrustedSetupOfBytesStandard.lean":
            raise ValueError("KZG trusted setup registration differs")
        for target, detail in scope["targets"].items():
            expected = ((2016, 5818823543) if "arm64" in target
                        else (2144, 26629081025) if "riscv64" in target
                        else (1888, 13162904848 if target.endswith("-sha") else 13175736226))
            if (detail["stack_bytes"], detail["step_bound"]) != expected:
                raise ValueError(f"KZG trusted setup budget differs for {target}")
        if scope["callees"] != ["crypto_bls_g1_uncompress", "crypto_bls_g2_uncompress"]:
            raise ValueError("KZG trusted setup callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Kzg.TrustedSetup.ofBytes", "EthLib/Cryptography/Kzg/TrustedSetup.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/KzgTrustedSetupOfBytes.lean"):
            raise ValueError("KZG trusted setup pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("KZG trusted setup pinned Sail fetch suffix differs")
    if proof.name == "bls-eth-fast-aggregate-verify":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_eth_fast_aggregate_verify_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsEthFastAggregateVerifyStandard.lean":
            raise ValueError("BLS Ethereum fast aggregate verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "validation_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps", "wrapper_steps", "short_steps", "fast_steps", "round_steps",
                  "aggregate_steps", "compression_steps", "resume_steps", "empty_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((4352, 704636, 10379054, 8559325, 86, 6, 23, 227377351, 7, 2, 66509387, 8, 25, 21, 42, 8569071, 64, 232969, 0, 57) if "arm64" in t
                           else (4496, 3224960, 23863011, 16645592, 247, 7, 31, 521987561, 15, 2, 164432722, 15, 39, 35, 42, 16664737, 255, 505396, 16, 69) if "riscv64" in t
                           else (4096, 1594072, 11595685, 8269444, 206, 6, 21, 274208731, 8, 2, 79116982, 8, 24, 20, 42, 8278640, 139, 502570, 0, 44) if t.endswith("-sha")
                           else (4096, 1595626, 15888943, 11691574, 206, 6, 21, 360595591, 8, 2, 108803932, 8, 24, 20, 42, 11704766, 139, 503902, 0, 44)) for t in claims}:
            raise ValueError("BLS Ethereum fast aggregate verification resource budgets differ")
        if any(d["step_bound"] != ("key_count * round_steps + aggregate_steps + ((parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + compression_steps + resume_steps) + fast_steps + wrapper_steps" if "riscv64" in target
                                     else "key_count * round_steps + aggregate_steps + compression_steps + (parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + fast_steps + wrapper_steps")
               for target, d in scope["targets"].items()):
            raise ValueError("BLS Ethereum fast aggregate verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_fast_verify"]:
            raise ValueError("BLS Ethereum fast aggregate verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsEthFastAggregateVerify.lean"):
            raise ValueError("BLS Ethereum fast aggregate verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("BLS Ethereum fast aggregate verification pinned Sail fetch suffix differs")
    if proof.name == "bls-fast-aggregate-verify-cached":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fast_aggregate_verify_cached_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFastAggregateVerifyCachedStandard.lean":
            raise ValueError("BLS cached fast aggregate verification registration differs")
        fields = ('stack_bytes', 'parser_steps', 'group_steps', 'negate_steps', 'hash_launch_steps', 'hash_entry_steps', 'hash_suffix_steps', 'hash_exit_steps', 'hash_branch_steps', 'pairing_steps', 'exit_steps', 'prefix_steps', 'round_steps', 'tail_steps', 'short_steps')
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((4352, 704636, 10379054, 111, 6, 23, 227377351, 7, 2, 66509387, 8, 46, 8569229, 57, 36) if "arm64" in t
                           else (4480, 3224960, 23863011, 362, 7, 31, 521987561, 15, 2, 164432722, 15, 138, 16664925, 57, 36) if "riscv64" in t
                           else (4160, 1594072, 11595685, 285, 6, 21, 274208731, 8, 2, 79116982, 8, 67, 8278763, 57, 36) if t.endswith("-sha")
                           else (4160, 1595626, 15888943, 285, 6, 21, 360595591, 8, 2, 108803932, 8, 67, 11704889, 57, 36)) for t in claims}:
            raise ValueError("BLS cached fast aggregate verification resource budgets differ")
        if any(d["step_bound"] != "prefix_steps + index_count * round_steps + (parser_steps + (group_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps))) + exit_steps + tail_steps)"
               for d in scope["targets"].values()):
            raise ValueError("BLS cached fast aggregate verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_key_validate_point", "crypto_bls_g1_add_affine", "crypto_bls_core_verify_point"]:
            raise ValueError("BLS cached fast aggregate verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.fastAggregateVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsFastAggregateVerifyCached.lean"):
            raise ValueError("BLS cached fast aggregate verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("BLS cached fast aggregate verification pinned Sail fetch suffix differs")
    if proof.name == "bls-fast-aggregate-verify":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_fast_aggregate_verify_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsFastAggregateVerifyStandard.lean":
            raise ValueError("BLS fast aggregate verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "validation_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps", "wrapper_steps", "short_steps", "fast_steps", "round_steps",
                  "aggregate_steps", "compression_steps", "resume_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((4352, 704636, 10379054, 8559325, 86, 6, 23, 227377351, 7, 2, 66509387, 8, 23, 21, 42, 8569071, 64, 232969, 0) if "arm64" in t
                           else (4496, 3224960, 23863011, 16645592, 247, 7, 31, 521987561, 15, 2, 164432722, 15, 37, 35, 42, 16664737, 255, 505396, 16) if "riscv64" in t
                           else (4096, 1594072, 11595685, 8269444, 206, 6, 21, 274208731, 8, 2, 79116982, 8, 22, 20, 42, 8278640, 139, 502570, 0) if t.endswith("-sha")
                           else (4096, 1595626, 15888943, 11691574, 206, 6, 21, 360595591, 8, 2, 108803932, 8, 22, 20, 42, 11704766, 139, 503902, 0)) for t in claims}:
            raise ValueError("BLS fast aggregate verification resource budgets differ")
        if any(d["step_bound"] != ("key_count * round_steps + aggregate_steps + ((parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + compression_steps + resume_steps) + fast_steps + wrapper_steps" if "riscv64" in target
                                     else "key_count * round_steps + aggregate_steps + compression_steps + (parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps) + fast_steps + wrapper_steps")
               for target, d in scope["targets"].items()):
            raise ValueError("BLS fast aggregate verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_fast_verify"]:
            raise ValueError("BLS fast aggregate verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.fastAggregateVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsFastAggregateVerify.lean"):
            raise ValueError("BLS fast aggregate verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("BLS fast aggregate verification pinned Sail fetch suffix differs")
    if proof.name == "bls-verify":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_verify_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsVerifyStandard.lean":
            raise ValueError("BLS verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "validation_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps", "wrapper_steps", "short_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((4064, 704636, 10379054, 8559325, 86, 6, 23, 227377351, 7, 2, 66509387, 8, 23, 21) if "arm64" in t
                           else (4192, 3224960, 23863011, 16645592, 247, 7, 31, 521987561, 15, 2, 164432722, 15, 37, 35) if "riscv64" in t
                           else (3840, 1594072, 11595685, 8269444, 206, 6, 21, 274208731, 8, 2, 79116982, 8, 22, 20) if t.endswith("-sha")
                           else (3840, 1595626, 15888943, 11691574, 206, 6, 21, 360595591, 8, 2, 108803932, 8, 22, 20)) for t in claims}:
            raise ValueError("BLS verification resource budgets differ")
        if any(d["step_bound"] != "parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps + wrapper_steps"
               for d in scope["targets"].values()):
            raise ValueError("BLS verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_core_verify"]:
            raise ValueError("BLS verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.verify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsVerify.lean"):
            raise ValueError("BLS verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("BLS verification pinned Sail fetch suffix differs")
    if proof.name == "bls-core-verify":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_core_verify_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsCoreVerifyStandard.lean":
            raise ValueError("Core verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "validation_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((3968, 704636, 10379054, 8559325, 86, 6, 23, 227377351, 7, 2, 66509387, 8) if "arm64" in t
                           else (4080, 3224960, 23863011, 16645592, 247, 7, 31, 521987561, 15, 2, 164432722, 15) if "riscv64" in t
                           else (3776, 1594072, 11595685, 8269444, 206, 6, 21, 274208731, 8, 2, 79116982, 8) if t.endswith("-sha")
                           else (3776, 1595626, 15888943, 11691574, 206, 6, 21, 360595591, 8, 2, 108803932, 8)) for t in claims}:
            raise ValueError("Core verification resource budgets differ")
        if any(d["step_bound"] != "parser_steps + (group_steps + (validation_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps)))) + exit_steps"
               for d in scope["targets"].values()):
            raise ValueError("Core verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_g2_uncompress", "crypto_bls_g2_in_subgroup",
                                "crypto_bls_key_validate_point", "crypto_bls_g1_neg",
                                "crypto_bls_hash_to_g2_point", "crypto_bls_pairing_check"]:
            raise ValueError("Core verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.coreVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsCoreVerify.lean"):
            raise ValueError("Core verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("Core verification pinned Sail fetch suffix differs")
    if proof.name == "bls-core-verify-point":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_core_verify_point_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsCoreVerifyPointStandard.lean":
            raise ValueError("Core point verification registration differs")
        fields = ("stack_bytes", "parser_steps", "group_steps", "negate_steps", "hash_launch_steps",
                  "hash_entry_steps", "hash_suffix_steps", "hash_exit_steps", "hash_branch_steps",
                  "pairing_steps", "exit_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((3968, 704636, 10379054, 111, 6, 23, 227377351, 7, 2, 66509387, 8) if "arm64" in t
                           else (4080, 3224960, 23863011, 362, 7, 31, 521987561, 15, 2, 164432722, 15) if "riscv64" in t
                           else (3776, 1594072, 11595685, 285, 6, 21, 274208731, 8, 2, 79116982, 8) if t.endswith("-sha")
                           else (3776, 1595626, 15888943, 285, 6, 21, 360595591, 8, 2, 108803932, 8)) for t in claims}:
            raise ValueError("Core point verification resource budgets differ")
        if any(d["step_bound"] != "parser_steps + (group_steps + (negate_steps + (hash_launch_steps + (hash_entry_steps + worker_steps + hash_suffix_steps + hash_exit_steps) + hash_branch_steps + pairing_steps))) + exit_steps"
               for d in scope["targets"].values()):
            raise ValueError("Core point verification instruction bound differs")
        if scope["callees"] != ["crypto_bls_g2_uncompress", "crypto_bls_g2_in_subgroup", "crypto_bls_g1_neg",
                                "crypto_bls_hash_to_g2_point", "crypto_bls_pairing_check"]:
            raise ValueError("Core point verification callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.coreVerify", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsCoreVerifyPoint.lean"):
            raise ValueError("Core point verification pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("Core point verification pinned Sail fetch suffix differs")
    if proof.name == "bls-pairing-check":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_pairing_check_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsPairingCheckStandard.lean":
            raise ValueError("Pairing check registration differs")
        fields = ("stack_bytes", "entry_steps", "one_steps", "dispatch_steps", "row_steps",
                  "final_steps", "compare_steps", "publish_steps", "exit_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((3856, 13, 43, 6, 26796852, 12915161, 392, 3, 7) if "arm64" in t
                           else (3952, 20, 307, 6, 65359268, 33713204, 392, 3, 15) if "riscv64" in t
                           else (3696, 13, 148, 6, 31564715, 15986817, 392, 3, 8) if t.endswith("-sha")
                           else (3696, 13, 148, 6, 43832657, 21137883, 392, 3, 8)) for t in claims}:
            raise ValueError("Pairing check resource budgets differ")
        if any(d["step_bound"] != "entry_steps + (one_steps + (dispatch_steps + (row_steps * count + final_steps) + compare_steps + publish_steps)) + exit_steps"
               for d in scope["targets"].values()):
            raise ValueError("Pairing check instruction bound differs")
        if scope["callees"] != ["crypto_bls_g2_affine", "crypto_bls_g1_affine", "crypto_bls_miller_loop",
                                "crypto_bls_fp12_conjugate", "crypto_bls_fp12_mul", "crypto_bls_final_exponentiation"]:
            raise ValueError("Pairing check callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.pairingCheck", "EthLib/Cryptography/Bls/Pairing.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsPairingCheck.lean"):
            raise ValueError("Pairing check pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("Pairing check pinned Sail fetch suffix differs")
    if proof.name == "bls-miller-loop":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_miller_loop_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsMillerLoopStandard.lean":
            raise ValueError("Miller loop registration differs")
        fields = ("stack_bytes", "entry_steps", "copy_steps", "one_steps", "setup_steps", "square_steps",
                  "resume_steps", "double_steps", "test_steps", "add_steps", "exit_steps")
        budgets = {t: tuple(d[key] for key in fields) for t, d in scope["targets"].items()}
        if budgets != {t: ((2912, 13, 42, 43, 3, 19790, 0, 37463, 2, 61943, 7) if "arm64" in t
                           else (2896, 20, 217, 307, 4, 51506, 1, 91615, 4, 150521, 15) if "riscv64" in t
                           else (2784, 13, 129, 148, 1, 24294, 0, 43195, 5, 71835, 8) if t.endswith("-sha")
                           else (2784, 13, 129, 148, 1, 32286, 0, 60733, 5, 100917, 8)) for t in claims}:
            raise ValueError("Miller loop resource budgets differ")
        if any(d["step_bound"] != "entry_steps + (count * copy_steps + one_steps + setup_steps + 63 * (2 + square_steps + resume_steps + (2 + count * double_steps) + (test_steps + (2 + count * add_steps) + 1) + 3)) + exit_steps"
               for d in scope["targets"].values()):
            raise ValueError("Miller loop instruction bound differs")
        if scope["callees"] != ["crypto_bls_fp12_square", "crypto_bls_miller_double",
                                "crypto_bls_fp12_mul_line", "crypto_bls_miller_add"]:
            raise ValueError("Miller loop callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.millerLoop", "EthLib/Cryptography/Bls/Pairing.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsMillerLoop.lean"):
            raise ValueError("Miller loop pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("Miller loop pinned Sail fetch suffix differs")
    if proof.name == "bls-sign":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_sign_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsSignStandard.lean":
            raise ValueError("signing registration differs")
        budgets = {t: (d["stack_bytes"], d["entry_steps"], d["suffix_steps"], d["exit_steps"],
                       d["multiply_steps"], d["compress_steps"])
                   for t, d in scope["targets"].items()}
        if budgets != {t: ((3136, 23, 227377351, 7, 10108866, 239644) if "arm64" in t
                           else (3232, 31, 521987561, 15, 23270969, 519200) if "riscv64" in t
                           else (2912, 21, 274208731, 8, 11051258, 513451) if t.endswith("-sha")
                           else (2912, 21, 360595591, 8, 15326756, 513451)) for t in claims}:
            raise ValueError("BLS signing resource budgets differ")
        if any(d["step_bound"] != "150 + (13 + (entry_steps + c.info.hash.plan.workerCost + suffix_steps + exit_steps)) + 2 + (7 + multiply_steps) + (7 + compress_steps) + 22"
               for d in scope["targets"].values()):
            raise ValueError("BLS signing XMD budget differs")
        if scope["callees"] != ["crypto_bls_secret_key", "crypto_bls_hash_to_g2_point",
                                "crypto_bls_g2_mul", "crypto_bls_g2_compress"]:
            raise ValueError("BLS signing callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Exports.signExport", "EthLib/Cryptography/Exports/Bls.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsSign.lean"):
            raise ValueError("signing pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("signing pinned Sail fetch suffix differs")
    if proof.name == "bls-hash-to-g2":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_hash_to_g2_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsHashToG2Standard.lean":
            raise ValueError("hash-to-G2 registration differs")
        budgets = {t: (d["stack_bytes"], d["front_steps"], d["entry_steps"], d["suffix_steps"],
                       d["exit_steps"], d["affine_steps"], d["publish_steps"])
                   for t, d in scope["targets"].items()}
        if budgets != {t: ((3296, 25, 23, 227377351, 7, 237465, 2113) if "arm64" in t
                           else (3392, 31, 31, 521987561, 15, 515099, 4008) if "riscv64" in t
                           else (3072, 22, 21, 274208731, 8, 507320, 2721) if t.endswith("-sha")
                           else (3072, 22, 21, 360595591, 8, 510650, 2721)) for t in claims}:
            raise ValueError("hash-to-G2 resource budgets differ")
        if any(d["step_bound"] != "front_steps + (entry_steps + c.info.hash.plan.workerCost + suffix_steps + exit_steps) + 96 + (6 + affine_steps) + publish_steps"
               for d in scope["targets"].values()):
            raise ValueError("hash-to-G2 XMD budget differs")
        if scope["callees"] != ["crypto_bls_hash_to_g2_point", "crypto_bls_g2_affine", "crypto_bls_fp_to_bytes"]:
            raise ValueError("hash-to-G2 callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Exports.hashToG2Export", "EthLib/Cryptography/Exports/Bls.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsHashToG2.lean"):
            raise ValueError("hash-to-G2 pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("hash-to-G2 pinned Sail fetch suffix differs")
    if proof.name == "bls-hash-to-g2-point":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_hash_to_g2_point_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsHashToG2PointStandard.lean":
            raise ValueError("hash-to-G2 point registration differs")
        budgets = {t: (d["stack_bytes"], d["entry_steps"], d["suffix_steps"], d["exit_steps"])
                   for t, d in scope["targets"].items()}
        if budgets != {t: ((3008, 23, 227377351, 7) if "arm64" in t else (3088, 31, 521987561, 15)
                           if "riscv64" in t else (2816, 21, 274208731, 8) if t.endswith("-sha")
                           else (2816, 21, 360595591, 8)) for t in claims}:
            raise ValueError("hash-to-G2 point resource budgets differ")
        if any(d["step_bound"] != "entry_steps + c.info.hash.plan.workerCost + suffix_steps + exit_steps"
               for d in scope["targets"].values()):
            raise ValueError("hash-to-G2 point XMD budget differs")
        if scope["callees"] != ["crypto_bls_xmd", "crypto_bls_fp_from_bytes64", "crypto_bls_simple_swu",
                                "crypto_bls_iso_map_g2", "crypto_bls_g2_add", "crypto_bls_clear_cofactor"]:
            raise ValueError("hash-to-G2 point callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.hashToG2", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsHashToG2Point.lean"):
            raise ValueError("hash-to-G2 point pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "5971":
            raise ValueError("hash-to-G2 point pinned Sail fetch suffix differs")
    if proof.name == "bls-simple-swu":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_simple_swu_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsSimpleSwuStandard.lean":
            raise ValueError("simple SWU registration differs")
        budgets = {t: (d["stack_bytes"], d["step_bound"]) for t, d in scope["targets"].items()}
        if budgets != {t: ((2432, 1882376) if "arm64" in t else (2544, 4247969)
                           if "riscv64" in t else (2368, 4122822) if t.endswith("-sha")
                           else (2368, 4133034)) for t in claims}:
            raise ValueError("SWU resource budgets differ")
        if scope["callees"] != ["crypto_bls_fp2_square", "crypto_bls_fp2_mul", "crypto_bls_fp2_add",
                                "crypto_bls_fp2_inverse", "crypto_bls_fp2_neg", "crypto_bls_fp_add",
                                "crypto_bls_swu_g", "crypto_bls_fp2_sqrt", "crypto_bls_fp2_sgn0"]:
            raise ValueError("SWU callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.HashToCurve.simpleSwu", "EthLib/Cryptography/Bls/HashToCurve.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsSimpleSwu.lean"):
            raise ValueError("simple SWU pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "1300":
            raise ValueError("simple SWU pinned Sail fetch suffix differs")
    if proof.name == "bls-aggregate":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_aggregate_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsAggregateStandard.lean":
            raise ValueError("signature aggregation registration differs")
        budgets = {target: (detail["steps_per_signature"], detail["fixed_steps"], detail["stack_bytes"])
                   for target, detail in scope["targets"].items()}
        if budgets != {target: ((734429, 239704, 3552) if "arm64" in target else (3294375, 519642, 3600)
                               if "riscv64" in target else (1627154, 509342, 3392) if target.endswith("-sha")
                               else (1641806, 513560, 3392)) for target in claims}:
            raise ValueError("Signature aggregation resource budgets differ")
        if scope["callees"] != ["crypto_bls_g2_uncompress", "crypto_bls_g2_add", "crypto_bls_g2_compress"]:
            raise ValueError("Signature aggregation callee coverage differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.Signatures.aggregate", "EthLib/Cryptography/Bls/Signatures.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsAggregate.lean"):
            raise ValueError("signature aggregation pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("signature aggregation pinned Sail fetch suffix differs")
    if proof.name == "bls-miller-add":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_miller_add_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsMillerAddStandard.lean":
            raise ValueError("Miller addition registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((40354, 2816) if "arm64" in target else (94553, 2784)
                               if "riscv64" in target else (45351, 2720) if target.endswith("-sha") else (63777, 2720))
                       for target in claims}:
            raise ValueError("Miller addition resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.millerAdd", "EthLib/Cryptography/Bls/Pairing.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsMillerAdd.lean"):
            raise ValueError("Miller addition pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("Miller addition pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-add":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_add_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2AddStandard.lean":
            raise ValueError("G2 addition registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((29801, 2048) if "arm64" in target else (69430, 2064)
                               if "riscv64" in target else (33090, 1984) if target.endswith("-sha") else (46188, 1984))
                       for target in claims}:
            raise ValueError("G2 addition resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G1.add", "EthLib/Cryptography/Bls/G1.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Add.lean"):
            raise ValueError("G2 addition pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("G2 addition pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-double":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_double_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2DoubleStandard.lean":
            raise ValueError("G2 doubling registration differs")
        budgets = {target: (detail["step_bound"], detail["stack_bytes"]) for target, detail in scope["targets"].items()}
        if budgets != {target: ((9235, 896) if "arm64" in target else (20602, 896)
                               if "riscv64" in target else (9528, 864) if target.endswith("-sha") else (13080, 864))
                       for target in claims}:
            raise ValueError("G2 doubling resource budgets differ")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"], reference["adapter"]) != (
                "EthLib.Cryptography.Bls.G1.double", "EthLib/Cryptography/Bls/G1.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8", "lean/Reference/BlsG2Double.lean"):
            raise ValueError("G2 doubling pinned EthLib reference differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0100":
            raise ValueError("G2 doubling pinned Sail fetch suffix differs")
    if proof.name == "bls-g2-affine":
        scope = json.loads((root / "lean/verification-scope.json").read_text())["bls_g2_affine_equal"]
        claims = {target: {"profile": detail["abi"], "theorems": detail["theorems"]}
                  for target, detail in scope["targets"].items()}
        if claims != proof.claims or scope["expected_statement"] != "tests/runner/lean/ExpectedBlsG2AffineStandard.lean":
            raise ValueError("G2 affine registration differs")
        reference = scope["reference"]
        if (reference["upstream_entry"], reference["upstream_file"], reference["ethlib_commit"]) != (
                "EthLib.Cryptography.Bls.G1.toAffine", "EthLib/Cryptography/Bls/G1.lean",
                "784bccaf1632af158cbe8fd7c056137cfd6c47b8"):
            raise ValueError("G2 affine pinned EthLib reference differs")
        if reference["specialization"] != "G2 = G1 (Fp2 F)":
            raise ValueError("G2 affine pinned EthLib specialization differs")
        if scope["targets"]["linux-riscv64"]["compressed_return_fetch_suffix_hex"] != "0000":
            raise ValueError("G2 affine pinned Sail fetch suffix differs")
    if proof.name == "ed25519-sign":
        from ed25519_sign_evidence import registration
        scope = registration(root)
        claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
                  for target, binding in scope["targets"].items()}
        if claims != proof.claims:
            raise ValueError("Ed25519 signing proof scope differs")
    if proof.name == "ed25519-verify":
        from ed25519_verify_evidence import registration
        claims = {target: {"profile": binding["abi"], "theorems": binding["theorems"]}
                  for target, binding in registration(root)["targets"].items()}
        if claims != proof.claims:
            raise ValueError("Ed25519 verification proof scope differs")
    if proof.name == "ed25519-hash":
        validate_ed25519_hash_requirements(root, proof)
    if proof.name == "ed25519-public-key":
        validate_ed25519_public_key_requirements(root, proof)
    if proof.name == "ed25519-expand":
        validate_ed25519_expand_requirements(root, proof)
    if proof.name == "kzg-fr-canonical":
        validate_canonical_requirements(root, proof)
    if proof.name == "kzg-fr-to-bytes":
        validate_fr_serializer_requirements(root, proof)
    if proof.name == "kzg-fr-from-bytes":
        validate_fr_parser_requirements(root, proof)
    if proof.name == "kzg-fr-from-u64":
        validate_fr_u64_requirements(root, proof)
    if proof.name == "kzg-fr-from-digest":
        validate_fr_digest_requirements(root, proof)
    if proof.name == "kzg-fr-pow":
        validate_fr_pow_requirements(root, proof)
    if proof.name == "kzg-fr-inverse":
        validate_fr_inverse_requirements(root, proof)
    if proof.name == "kzg-bit-reversal":
        validate_bit_reversal_requirements(root, proof)
    if proof.name == "kzg-cell-challenge":
        item = json.loads((root / "lean/verification-scope.json").read_text())["kzg_cell_challenge_equal"]
        claims = {target: {"profile": record["abi"], "theorems": record["theorems"]}
                  for target, record in item["targets"].items()}
        if claims != proof.claims or item["expected_statement"] != "tests/runner/lean/ExpectedKzgCellChallenge.lean":
            raise ValueError("KZG cell challenge registration differs")
        if (item["reference"]["commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8" or
                item["reference"]["entry"] != "EthLib.Cryptography.Kzg.computeVerifyCellKzgProofBatchChallenge"):
            raise ValueError("KZG cell challenge EthLib reference differs")
        contract = (root / proof.documentation).read_text().split("## Function `crypto_kzg_cell_challenge`\n", 1)[-1]
        contract = contract.split("\n## ", 1)[0]
        if ("crypto_kzg_cell_challenge(request, scratch, result) -> status" not in contract or
                any(contract.count(f"### {name}\n") != 1 for name in
                    ("Caller must", "Function does", "Function never", "ABI", "Proofs"))):
            raise ValueError("KZG cell challenge ABI or proof requirements differ")
    if proof.name == "kzg-challenge":
        item = json.loads((root / "lean/verification-scope.json").read_text())["kzg_challenge_equal"]
        claims = {target: {"profile": record["abi"], "theorems": record["theorems"]}
                  for target, record in item["targets"].items()}
        if claims != proof.claims or item["expected_statement"] != "tests/runner/lean/ExpectedKzgChallenge.lean":
            raise ValueError("KZG challenge registration differs")
        if (item["reference"]["commit"] != "784bccaf1632af158cbe8fd7c056137cfd6c47b8" or
                item["reference"]["entry"] != "EthLib.Cryptography.Kzg.computeChallenge"):
            raise ValueError("KZG challenge EthLib reference differs")
        contract = (root / proof.documentation).read_text().split("## Function `crypto_kzg_challenge`\n", 1)[-1]
        contract = contract.split("\n## ", 1)[0]
        if ("crypto_kzg_challenge(blob, commitment, work, result) -> u64" not in contract or
                any(contract.count(f"### {name}\n") != 1 for name in
                    ("Caller must", "Function does", "Function never", "ABI", "Proofs"))):
            raise ValueError("KZG challenge ABI or proof requirements differ")
    if proof.name == "kzg-domain":
        validate_domain_requirements(root, proof)
    if proof.name == "kzg-roots-of-unity":
        validate_roots_requirements(root, proof)
    if proof.name == "kzg-blob-to-poly":
        validate_kzg_blob_to_poly_requirements(root, proof)
    if proof.name == "bls-fp6-mul-v":
        validate_bls_fp6_mul_v_requirements(root, proof)
    if proof.name == "kzg-shift-vals":
        validate_kzg_shift_vals_requirements(root, proof)
    if proof.name == "bls-fp2-mul":
        validate_bls_fp2_mul_requirements(root, proof)
    if proof.name == "bls-fp2-square":
        validate_bls_fp2_square_requirements(root, proof)
    if proof.name == "bls-fp2-inverse":
        validate_bls_fp2_inverse_requirements(root, proof)
    if proof.name == "p256-ecdh":
        validate_p256_ecdh_requirements(root, proof)
    if proof.name == "p256-point-load":
        validate_p256_point_load_requirements(root, proof)
    if proof.name == "bls-fp2-sqrt":
        validate_bls_fp2_sqrt_requirements(root, proof)
    if proof.name == "bls-g1-add-affine":
        validate_bls_g1_add_affine_requirements(root, proof)
    if proof.name == "bls-fp6-inverse":
        validate_bls_fp6_inverse_requirements(root, proof)
    if proof.name == "bls-fp12-inverse":
        validate_bls_fp12_inverse_requirements(root, proof)
    if proof.name == "bls-fp12-mul":
        validate_bls_fp12_mul_requirements(root, proof)
    if proof.name == "bls-fp12-cyclotomic-square":
        validate_bls_fp12_cyclotomic_square_requirements(root, proof)
    if proof.name == "bls-fp12-mul-line":
        validate_bls_fp12_mul_line_requirements(root, proof)
    if proof.name == "bls-final-exponentiation":
        validate_bls_final_exponentiation_requirements(root, proof)
    if proof.name == "kzg-interpolate":
        validate_kzg_interpolate_requirements(root, proof)
    if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
        validate_kzg_compute_verify_cell_kzg_proof_batch_challenge_requirements(root, proof)
    if proof.name == "kzg-compute-challenge":
        validate_kzg_compute_challenge_requirements(root, proof)
    if proof.name == "kzg-compute-blob-kzg-proof":
        validate_kzg_compute_blob_kzg_proof_requirements(root, proof)
    if proof.name == "kzg-compute-kzg-proof":
        validate_kzg_compute_kzg_proof_requirements(root, proof)
    if proof.name == "kzg-blob-to-kzg-commitment":
        validate_kzg_blob_to_kzg_commitment_requirements(root, proof)
    if proof.name == "kzg-compute-cells-and-kzg-proofs":
        validate_kzg_compute_cells_and_kzg_proofs_requirements(root, proof)
    if proof.name == "kzg-compute-cells":
        validate_kzg_compute_cells_requirements(root, proof)
    if proof.name == "kzg-extended-cells":
        validate_kzg_extended_cells_requirements(root, proof)
    if proof.name == "kzg-coset-fft":
        validate_kzg_coset_fft_requirements(root, proof)
    if proof.name == "kzg-eval-to-coeff":
        validate_kzg_eval_to_coeff_requirements(root, proof)
    if proof.name == "kzg-g1-lincomb":
        validate_kzg_g1_lincomb_requirements(root, proof)
    if proof.name == "kzg-g1-fft":
        validate_kzg_g1_fft_requirements(root, proof)
    if proof.name == "kzg-fft":
        validate_kzg_fft_requirements(root, proof)
    if proof.name == "kzg-fk20":
        validate_kzg_fk20_requirements(root, proof)
    if proof.name == "kzg-proof-impl":
        validate_kzg_proof_impl_requirements(root, proof)
    if proof.name == "kzg-evaluate":
        validate_kzg_evaluate_requirements(root, proof)
    if proof.name == "kzg-quotient-in-domain":
        validate_kzg_quotient_in_domain_requirements(root, proof)
    if proof.name == "kzg-batch-inverse":
        validate_kzg_batch_inverse_requirements(root, proof)
    if proof.name == "bls-key-cache-fill":
        validate_bls_key_cache_fill_requirements(root, proof)
    if proof.name == "bls-eth-aggregate-pubkeys":
        validate_bls_eth_aggregate_pubkeys_requirements(root, proof)
    if proof.name == "bls-aggregate-keys":
        validate_bls_aggregate_keys_requirements(root, proof)
    if proof.name == "bls-sk-to-pk":
        validate_bls_sk_to_pk_requirements(root, proof)
    if proof.name == "bls-iso-map-g2":
        validate_bls_iso_map_g2_requirements(root, proof)
    if proof.name == "bls-swu-g":
        validate_bls_swu_g_requirements(root, proof)
    if proof.name == "bls-fp12-cyclotomic-pow":
        validate_bls_fp12_cyclotomic_pow_requirements(root, proof)
    if proof.name == "bls-fp12-frobenius":
        validate_bls_fp12_frobenius_requirements(root, proof)
    if proof.name == "bls-fp12-square":
        validate_bls_fp12_square_requirements(root, proof)
    if proof.name == "bls-fp6-mul":
        validate_bls_fp6_mul_requirements(root, proof)
    if proof.name == "kzg-cell-indices":
        validate_kzg_cell_indices_requirements(root, proof)
    if proof.name == "kzg-validate-g1":
        validate_kzg_validate_g1_requirements(root, proof)
    if proof.name == "bls-key-validate-point":
        validate_bls_key_validate_point_requirements(root, proof)
    if proof.name == "bls-key-validate":
        validate_bls_key_validate_requirements(root, proof)
    gitlink = subprocess.check_output(["git", "-C", root, "ls-tree", "HEAD", "lean/Imports/arm64"], text=True).split()
    if len(gitlink) != 4 or gitlink[:2] != ["160000", "commit"]:
        raise ValueError("missing pinned ARM64 ISA model")
    scope = json.loads((root / "lean/verification-scope.json").read_text())
    return {
        "schema": 1, "proof_id": "equal", "claims": proof.claims,
        "expected_statement": expected_statement(proof),
        "source_closure_sha256": sha256(raw_json(source_hashes(root, proof))),
        "arm64_isa_commit": gitlink[2],
        "sail_model_commit": model_pin(root),
        "lean_dependencies": json.loads((root / "lake-manifest.json").read_text()),
        "standard_commit": scope["standard"]["commit"],
        **({"ethlib": scope[proof.name.replace("-", "_") + "_equal"]["reference"]}
           if isinstance(proof, KzgBatchProof) else {}),
        **({"ethlib": scope[proof.name.replace("-", "_") + "_equal"]["reference"]}
           if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "kzg-challenge", "kzg-cell-challenge", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-domain", "sha512-update", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "bls-fp2-sub", "bls-fp2-mul-nr", "bls-fp2-mul-fp", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"} else {}),
        **({"rfc8032": scope[proof.name.replace("-", "_") + "_equal"]["reference"]}
           if proof.name in {"ed25519-fe-mul", "ed25519-fe-pow", "ed25519-point-encode", "ed25519-point-double", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "ed25519-expand", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify", "ed25519-scalar-reduce"} else {}),
    }


def validate_manifest(root, raw, expected_sha256, proof=HMAC):
    if not re.fullmatch(r"[a-f0-9]{64}", expected_sha256):
        raise ValueError(f"external {proof.name} manifest digest differs")
    if raw.startswith(COMPACT_MANIFEST):
        pinned = json.loads(raw[len(COMPACT_MANIFEST):])
        if type(pinned) is not dict or set(pinned) != set(COMPACT_MANIFEST_FIELDS):
            raise ValueError(f"invalid compact {proof.name} manifest")
        selected = manifest(root, proof)
        if any(pinned[field] != selected[field] for field in COMPACT_MANIFEST_FIELDS):
            raise ValueError(f"external {proof.name} statements or semantic source closure differ")
        # The external payload carries the reviewed statement and closure hash.
        # Its separate digest still selects the complete canonical manifest.
        selected.update(pinned)
        if sha256(raw_json(selected)) != expected_sha256:
            raise ValueError(f"external {proof.name} manifest digest differs")
        return selected
    if raw.startswith(COMPACT_DIGEST_MANIFEST):
        pinned = json.loads(raw[len(COMPACT_DIGEST_MANIFEST):])
        if type(pinned) is not dict or set(pinned) != set(COMPACT_DIGEST_MANIFEST_FIELDS):
            raise ValueError(f"invalid compact {proof.name} manifest")
        selected = manifest(root, proof)
        if (pinned["expected_statement_sha256"] != sha256(selected["expected_statement"].encode())
                or pinned["source_closure_sha256"] != selected["source_closure_sha256"]):
            raise ValueError(f"external {proof.name} statements or semantic source closure differ")
        if sha256(raw_json(selected)) != expected_sha256:
            raise ValueError(f"external {proof.name} manifest digest differs")
        return selected
    if sha256(raw) != expected_sha256:
        raise ValueError(f"external {proof.name} manifest digest differs")
    selected = json.loads(raw)
    if selected != manifest(root, proof):
        raise ValueError(f"external {proof.name} statements or semantic source closure differ")
    return selected


def ed25519_scalar_reduce_bridge_checks():
    return {"rfc8032_reduction_axiom_audit": [
        "Crypto.Ed25519.ScalarReduce.order_eq_rfc",
        "Crypto.Ed25519.ScalarReduce.reference_eq_rfc"],
        "rfc8032_reduction_kernel_replay": "fresh kernel; successful exit"}


def ed25519_scalar_mul_bridge_checks():
    return {"rfc8032_specialization_axiom_audit": sorted([
        "Crypto.Ed25519.ScalarMul.generic_at_order",
        "Crypto.Ed25519.ScalarMul.rfcMontgomery_value",
        "Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced",
        "Crypto.Ed25519.ScalarAdd.caller_record_is_order"]),
        "rfc8032_specialization_kernel_replay": "fresh kernel; successful exit"}


def ed25519_fe_mul_bridge_checks():
    return {"rfc8032_field_axiom_audit": sorted([
        "Crypto.Ed25519.FeMul.reference_value", "Crypto.Ed25519.FeMul.reference_rfc"]),
        "rfc8032_field_kernel_replay": "fresh kernel; successful exit"}


def ed25519_add_bridge_checks():
    return {"rfc8032_field_axiom_audit": sorted([
        "Crypto.Ed25519.Add.reference_value", "Crypto.Ed25519.Add.reference_rfc"]),
        "rfc8032_field_kernel_replay": "fresh kernel; successful exit"}


def ed25519_sub_bridge_checks():
    return {"rfc8032_field_axiom_audit": sorted([
        "Crypto.Ed25519.Sub.reference_value", "Crypto.Ed25519.Sub.reference_rfc"]),
        "rfc8032_field_kernel_replay": "fresh kernel; successful exit"}


def ed25519_freeze_bridge_checks():
    return {"rfc8032_field_axiom_audit": sorted([
        "Crypto.Ed25519.Freeze.modulus_eq_rfc", "Crypto.Ed25519.Freeze.rfcFreeze_value",
        "Crypto.Ed25519.Freeze.rfcFreeze_canonical"]),
        "rfc8032_field_kernel_replay": "fresh kernel; successful exit"}


def ed25519_scalar_add_bridge_checks():
    return {"rfc8032_specialization_axiom_audit": [
        "Crypto.Ed25519.ScalarAdd.generic_at_order",
        "Crypto.Ed25519.ScalarAdd.caller_record_is_order"],
        "rfc8032_specialization_kernel_replay": "fresh kernel; successful exit"}


def sha512_update_bridge_checks():
    return {
        "ethlib_axiom_audit": ["Crypto.Reference.SHA512Update.seeded_chain_agrees"],
        "ethlib_kernel_replay": "fresh kernel; successful exit",
        "arm64_fpcr_audit": "Crypto.SHA512Update.ARM64.sha512_update.equal",
    }


def sha512_one_shot_bridge_checks():
    return {
        "ethlib_axiom_audit": ["Crypto.Reference.SHA512Digest.upstream_agrees"],
        "ethlib_kernel_replay": "fresh kernel; successful exit",
        "arm64_fpcr_audit": "Crypto.SHA512OneShot.ARM64.sha512.equal",
    }


def sha512_final_bridge_checks():
    return {
        "ethlib_axiom_audit": sorted([
            "Crypto.Reference.SHA512Final.upstream_padding",
            "Crypto.Reference.SHA512Final.seededChain_agrees",
            "Crypto.Reference.SHA512Final.seededDigest_agrees",
        ]),
        "ethlib_kernel_replay": "fresh kernel; successful exit",
    }


def fresh_sha512_stream_audit(root, selected_statement, proof, *, replay):
    """Run the pinned typed claim and actual Sail and FPCR audits."""
    suite = ROOT / "tests/runner/lean"
    module_family = proof.module.split(".")[0]
    checks = sha512_update_bridge_checks() if proof == SHA512_UPDATE else sha512_one_shot_bridge_checks()
    rv_claim, = (theorem for theorem in proof.theorems if ".RISCV64." in theorem)
    eth_module = "EthLibUpdate" if proof == SHA512_UPDATE else "EthLibDigest"
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
        if not (root / ".lake/packages/mathlib").is_dir() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
        subprocess.run(["lake", "build", f"+Proofs.{module_family}.AllEqual:olean", "+Proofs.SailClaimAudit:olean"],
                       cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    with TemporaryDirectory(prefix=f"{proof.name}-audit-") as scratch:
        statement = Path(scratch) / f"Expected{module_family}.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
    output = subprocess.check_output([*lean, suite / f"Check{module_family}.lean"], cwd=root, text=True)
    axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", output, re.MULTILINE)
    sail = [line for line in output.splitlines() if line.startswith("SAIL CLAIM PASS ")]
    fpcr = [line for line in output.splitlines() if line.startswith("FPCR CLAIM PASS ")]
    if (len(axioms) != 3 or {name for name, _ in axioms} != proof.theorems or
            any(set(names.split(", ")) != {"propext", "Quot.sound", "Classical.choice"} for _, names in axioms) or
            sail != [f"SAIL CLAIM PASS {rv_claim}"] or
            fpcr != ["FPCR CLAIM PASS " + checks["arm64_fpcr_audit"]]):
        raise ValueError(f"fresh {proof.name} axiom, Sail or FPCR audit differs")
    print(output, end="")
    if replay:
        for isa, module in (("ARM64", "ARM64Equal"), ("X86_64", "X86Equal"), ("RISCV64", "RISCV64Equal")):
            claim, = (name for name in proof.theorems if isa in name.split("."))
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.{module_family}.{module}", claim],
                           cwd=root, check=True)
        subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.{module_family}.{eth_module}",
                        checks["ethlib_axiom_audit"][0]], cwd=root, check=True)


def fresh_bls_g1_affine_replay(root, build, selected_statement, evidence_dir, support):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    proof = BLS_G1_AFFINE
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError("G1 affine requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.BlsG1AffineEqual:olean", "+Proofs.BlsG1Affine.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="bls-g1-affine-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / "ExpectedBlsG1AffineStandard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / "BlsG1AffineVectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError("G1 affine fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / "CheckBlsG1Affine.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != 4 or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError("G1 affine fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError("G1 affine fresh Sail audit differs")
        checks = bls_g1_affine_checks()
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError("G1 affine fresh FPCR audit differs")
        for isa, module in (("ARM64", "ARMAmbient"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVAmbient")):
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.BlsG1Affine.{module}", *names],
                           cwd=root, check=True)
        for module, name in zip(("Proofs.BlsG1Affine.ARMAmbient", "Proofs.KzgFrPow.ARMFPCR"),
                                checks["arm64_fpcr_replayed"]):
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I", ROOT / "tests/runner/test_bls_g1_affine_linked_images.py",
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError("G1 affine fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_bls_g1_affine_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"G1 affine fresh {kind} vector evidence differs")


def fresh_bls_g2_affine_replay(root, build, selected_statement, evidence_dir, support):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    proof = BLS_G2_AFFINE
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError("G2 affine requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.BlsG2AffineEqual:olean", "+Proofs.BlsG2Affine.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="bls-g2-affine-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / "ExpectedBlsG2AffineStandard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / "BlsG2AffineVectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError("G2 affine fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / "CheckBlsG2Affine.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != 4 or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError("G2 affine fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError("G2 affine fresh Sail audit differs")
        checks = bls_g2_affine_checks()
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError("G2 affine fresh FPCR audit differs")
        for isa, module in (("ARM64", "ARMAmbient"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVAmbient")):
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.BlsG2Affine.{module}", *names],
                           cwd=root, check=True)
        for module, name in zip(("Proofs.BlsG2Affine.ARMAmbient", "Proofs.KzgFrPow.ARMFPCR"),
                                checks["arm64_fpcr_replayed"]):
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I", ROOT / "tests/runner/test_bls_g2_affine_linked_images.py",
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError("G2 affine fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_bls_g2_affine_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"G2 affine fresh {kind} vector evidence differs")


def fresh_bls_g2_compress_replay(root, build, selected_statement, evidence_dir, support):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    proof = BLS_G2_COMPRESS
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError("G2 compression requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.BlsG2CompressEqual:olean", "+Proofs.BlsG2Compress.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="bls-g2-compress-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / "ExpectedBlsG2CompressStandard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / "BlsG2CompressVectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError("G2 compression fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / "CheckBlsG2Compress.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != 4 or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError("G2 compression fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError("G2 compression fresh Sail audit differs")
        checks = bls_g2_compress_checks()
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError("G2 compression fresh FPCR audit differs")
        for isa, module in (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual")):
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            for name in names:
                selected = "X86ADXEqual" if ".ADX." in name else module
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.BlsG2Compress.{selected}", name],
                               cwd=root, check=True)
        for module, name in zip(("Proofs.BlsG2Compress.ARMEqual", "Proofs.KzgFrPow.ARMFPCR"),
                                checks["arm64_fpcr_replayed"]):
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I", ROOT / "tests/runner/test_bls_g2_compress_linked_images.py",
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError("G2 compression fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_bls_g2_compress_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"G2 compression fresh {kind} vector evidence differs")


def fresh_bls_psi2_replay(root, build, selected_statement, evidence_dir, support):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    proof = BLS_PSI2
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError("G2 psi2 requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.BlsPsi2Equal:olean", "+Proofs.BlsPsi2.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="bls-psi2-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / "ExpectedBlsPsi2Standard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / "BlsPsi2Vectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError("G2 psi2 fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / "CheckBlsPsi2.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != 4 or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError("G2 psi2 fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError("G2 psi2 fresh Sail audit differs")
        checks = bls_psi2_checks()
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError("G2 psi2 fresh FPCR audit differs")
        for isa, module in (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual")):
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            for name in names:
                selected = "X86ADXEqual" if ".ADX." in name else module
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.BlsPsi2.{selected}", name],
                               cwd=root, check=True)
        for module, name in zip(("Proofs.BlsPsi2.ARMEqual", "Proofs.KzgFrPow.ARMFPCR"),
                                checks["arm64_fpcr_replayed"]):
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I", ROOT / "tests/runner/test_bls_psi2_linked_images.py",
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError("G2 psi2 fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_bls_psi2_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"G2 psi2 fresh {kind} vector evidence differs")


def fresh_bls_psi_replay(root, build, selected_statement, evidence_dir, support):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    proof = BLS_PSI
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError("G2 psi requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.BlsPsiEqual:olean", "+Proofs.BlsPsi.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix="bls-psi-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / "ExpectedBlsPsiStandard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / "BlsPsiVectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError("G2 psi fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / "CheckBlsPsi.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != 4 or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError("G2 psi fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError("G2 psi fresh Sail audit differs")
        checks = bls_psi_checks()
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError("G2 psi fresh FPCR audit differs")
        for isa, module in (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual")):
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            for name in names:
                selected = "X86ADXEqual" if ".ADX." in name else module
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"Proofs.BlsPsi.{selected}", name],
                               cwd=root, check=True)
        for module, name in zip(("Proofs.BlsPsi.ARMEqual", "Proofs.KzgFrPow.ARMFPCR"),
                                checks["arm64_fpcr_replayed"]):
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
        mutations = subprocess.check_output([sys.executable, "-I", ROOT / "tests/runner/test_bls_psi_linked_images.py",
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError("G2 psi fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / "tests/runner/check_bls_psi_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"G2 psi fresh {kind} vector evidence differs")


def fresh_bls_g2_group_replay(proof, root, build, selected_statement, evidence_dir, support, *, replay=True):
    """Re-elaborate the external claim and check the linked call on the exact build."""
    module_stem = proof.namespace.replace(".", "")
    stem = proof.name.replace("-", "_")
    suite = ROOT / "tests/runner/lean"
    if support.get("replay_origin") is not None:
        raise ValueError(f"{proof.name} requires fresh kernel replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    audit_module = (f"Proofs.{module_stem}.SailClaimAudit" if proof in (BLS_ETH_FAST_AGGREGATE_VERIFY, BLS_FAST_AGGREGATE_VERIFY_CACHED, BLS_FAST_AGGREGATE_VERIFY, BLS_FAST_VERIFY, BLS_VERIFY, BLS_CORE_VERIFY, BLS_CORE_VERIFY_POINT, BLS_PAIRING_CHECK)
                    else "Proofs.SailClaimAudit")
    subprocess.run(["lake", "build", f"+Proofs.{module_stem}Equal:olean", f"+{audit_module}:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--trust=0", "--tstack=400000"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with TemporaryDirectory(prefix=f"{proof.name}-replay-") as scratch:
        scratch = Path(scratch)
        statement = scratch / f"Expected{module_stem}Standard.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, statement], cwd=root, check=True)
        vectors_log = subprocess.check_output([*lean, suite / f"{module_stem}Vectors.lean"], cwd=root)
        if vectors_log != (evidence_dir / f"{proof.name}-vectors.log").read_bytes():
            raise ValueError(f"{proof.name} fresh Lean reference vector log differs")
        audit = subprocess.check_output([*lean, suite / f"Check{module_stem}.lean"], cwd=root, text=True)
        axioms = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        if (len(axioms) != (3 if proof in (BLS_XMD, BLS_EXPAND_MESSAGE_XMD) else 4) or {decl for decl, _ in axioms} != proof.theorems
                or any(set(names.split(", ")) != allowed for _, names in axioms)):
            raise ValueError(f"{proof.name} fresh axiom audit differs")
        rv_claim, = (name for name in proof.theorems if ".RISCV64." in name)
        if f"SAIL CLAIM PASS {rv_claim}" not in audit.splitlines():
            raise ValueError(f"{proof.name} fresh Sail audit differs")
        checks = bls_g2_group_checks(proof)
        frames = re.findall(r"^FPCR FRAME PASS ([\w.]+):", audit, re.M)
        if frames != checks["arm64_fpcr_replayed"]:
            raise ValueError(f"{proof.name} fresh FPCR audit differs")
        modules = (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual"))
        if proof is BLS_G2_UNCOMPRESS:
            modules = (("ARM64", "ARMImageEqual"), ("X86_64", "X86ImageEqual"), ("RISCV64", "RISCVImageEqual"))
        if proof is BLS_G2_MUL:
            modules = (("ARM64", "ARMEqual"), ("X86_64", "X86StandardEqual"), ("RISCV64", "RISCVStandardEqual"))
            subprocess.run([sys.executable, "-I", "tests/runner/generate_bls_g2_mul_sail.py", "--check"],
                           cwd=root, check=True)
        if proof is BLS_G2_IN_SUBGROUP:
            subprocess.run([sys.executable, "-I", "tests/runner/generate_bls_g2_in_subgroup_sail.py", "--check"],
                           cwd=root, check=True)
        if proof is BLS_CLEAR_COFACTOR:
            subprocess.run([sys.executable, "-I", "tests/runner/generate_bls_clear_cofactor_sail.py", "--check"],
                           cwd=root, check=True)
        if proof is BLS_G2_MUL_NEG_X:
            subprocess.run([sys.executable, "-I", "tests/runner/generate_bls_g2_mul_neg_x_sail.py", "--check"],
                           cwd=root, check=True)
        frame_modules = (f"Proofs.{module_stem}.{dict(modules)['ARM64']}", "Proofs.KzgFrPow.ARMFPCR")
        mutation = [ROOT / f"tests/runner/test_{stem}_linked_images.py"]
        if proof in (BLS_MILLER_DOUBLE, BLS_MILLER_ADD):
            frame_modules = ("Proofs.BlsMiller.ARMFPCR", "Proofs.BlsMiller.ARMFPCR")
            mutation = [ROOT / "tests/runner/test_bls_miller_linked_images.py", "--step", stem.split("_")[-1]]
        if proof is BLS_FAST_VERIFY:
            frame_modules = ("Proofs.BlsFastVerify.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is KZG_VERIFY_BLOB_KZG_PROOF:
            frame_modules = ("Proofs.KzgVerifyBlobKzgProof.ARMInvocation", "Proofs.KzgVerifyBlobKzgProof.ARMHardware")
        if proof is KZG_VERIFY_KZG_PROOF:
            frame_modules = ("Proofs.KzgVerifyKzgProof.ARMInvocation", "Proofs.KzgFrPow.ARMFPCR")
        if proof is KZG_VERIFY_IMPL:
            frame_modules = ("Proofs.KzgVerifyImpl.ARMInvocation", "Proofs.KzgFrPow.ARMFPCR")
        if proof is KZG_TRUSTED_SETUP_OF_BYTES:
            frame_modules = ("Proofs.KzgTrustedSetupOfBytes.ARMInvocation", "Proofs.KzgFrPow.ARMFPCR")
        if proof is BLS_ETH_FAST_AGGREGATE_VERIFY:
            frame_modules = ("Proofs.BlsEthFastAggregateVerify.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_FAST_AGGREGATE_VERIFY_CACHED:
            frame_modules = ("Proofs.BlsFastAggregateVerifyCached.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_FAST_AGGREGATE_VERIFY:
            frame_modules = ("Proofs.BlsFastAggregateVerify.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_VERIFY:
            frame_modules = ("Proofs.BlsVerify.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_CORE_VERIFY:
            frame_modules = ("Proofs.BlsCoreVerify.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_CORE_VERIFY_POINT:
            frame_modules = ("Proofs.BlsCoreVerifyPoint.ARMInvocation", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_PAIRING_CHECK:
            frame_modules = ("Proofs.BlsPairingCheck.ARMInvocation", "Proofs.KzgFrPow.ARMFPCR")
        if proof is BLS_MILLER_LOOP:
            frame_modules = ("Proofs.BlsMillerLoop.ARMInvocation", "Proofs.KzgFrPow.ARMFPCR")
        if proof is BLS_SIGN:
            frame_modules = ("Proofs.BlsSign.ARMAmbient", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_HASH_TO_G2:
            frame_modules = ("Proofs.BlsHashToG2.ARMAmbient", "Proofs.BlsXmd.ARMSchedule")
        if proof is BLS_HASH_TO_G2_POINT:
            frame_modules = ("Proofs.BlsHashToG2Point.ARMAmbient", "Proofs.BlsXmd.ARMSchedule")
        if proof in (BLS_AGGREGATE, BLS_SIMPLE_SWU):
            frame_modules = (f"Proofs.{module_stem}.ARMFPCR",) * 2
        if proof in (BLS_XMD, BLS_EXPAND_MESSAGE_XMD):
            frame_modules = ("Proofs.BlsXmd.ARMSchedule", "Proofs.BlsXmd.ARMSchedule")
            mutation = [ROOT / "tests/runner/test_bls_xmd_linked_images.py"]
        def replay_module(entry):
            isa, module = entry
            names = sorted(decl for decl in proof.theorems if isa in decl.split("."))
            extra_mods = frame_modules if isa == "ARM64" else ()
            extra_names = tuple(dict.fromkeys(checks["arm64_fpcr_replayed"])) if isa == "ARM64" else ()
            module_spec = "+".join(dict.fromkeys([f"Proofs.{module_stem}.{module}", *extra_mods]))
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean",
                            module_spec, *dict.fromkeys([*names, *extra_names])], cwd=root, check=True)

        workers = max(1, min(3, int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "1"))))
        if replay:
            arm_entries = [m for m in modules if m[0] == "ARM64"]
            other_entries = [m for m in modules if m[0] != "ARM64"]
            for entry in arm_entries:
                replay_module(entry)
            other_workers = max(2 if os.getenv("GITHUB_ACTIONS") else 1, min(2, workers))
            with ThreadPoolExecutor(max_workers=other_workers) as pool:
                list(pool.map(replay_module, other_entries))
        mutations = subprocess.check_output([sys.executable, "-I", *mutation,
                                             "--build", build.resolve(), "--source-root", root], cwd=root, text=True)
        if mutations.splitlines() != checks["linked_mutations"]:
            raise ValueError(f"{proof.name} fresh mutation checks differ")
        vectors = Path(os.environ.get("BLS_VECTORS", "vectors")).resolve()
        env = dict(os.environ, ASM_CRYPTO_BUILD=str(build.resolve()), ASM_CRYPTO_VERIFICATION_OUTPUT=str(scratch),
                   BLS_VECTORS=str(vectors))
        subprocess.run([ROOT / f"tests/runner/check_{stem}_native.sh"], env=env, check=True)
        for kind in ("direct", "production"):
            name = f"{proof.name}-{kind}.log"
            if (scratch / name).read_bytes() != (evidence_dir / name).read_bytes():
                raise ValueError(f"{proof.name} fresh {kind} vector evidence differs")


def fresh_bls_fp2_mul_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP2_MUL, bls_fp2_mul_checks(),
                        "BlsFp2MulStandard", "test_bls_fp2_mul_standard_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp2_square_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP2_SQUARE, bls_fp2_square_checks(),
                        "BlsFp2SquareStandard", "test_bls_fp2_square_standard_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp2_inverse_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP2_INVERSE, bls_fp2_inverse_checks(),
                        "BlsFp2Inverse", "test_bls_fp2_inverse_linked_images.py",
                        "Proofs.BlsFp2Inverse.SailClaimAudit")


def fresh_p256_ecdh_replay(root, build, support):
    fresh_profile_replay(root, build, support, P256_ECDH, p256_ecdh_checks(),
                        "P256ECDH", "test_p256_ecdh_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_p256_point_load_replay(root, build, support):
    fresh_profile_replay(root, build, support, P256_POINT_LOAD, p256_point_load_checks(),
                        "P256PointLoad", "test_p256_point_load_linked_images.py",
                        "Proofs.P256PointLoad.SailClaimAudit")


def fresh_bls_fp2_sqrt_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP2_SQRT, bls_fp2_sqrt_checks(),
                        "BlsFp2Sqrt", "test_bls_fp2_sqrt_linked_images.py",
                        "Proofs.BlsFp2Sqrt.SailClaimAudit")


def fresh_bls_g1_add_affine_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_G1_ADD_AFFINE, bls_g1_add_affine_checks(),
                        "BlsG1AddAffine", "test_bls_g1_add_affine_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp6_inverse_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP6_INVERSE, bls_fp6_inverse_checks(),
                        "BlsFp6Inverse", "test_bls_fp6_inverse_linked_images.py",
                        "Proofs.BlsFp6Inverse.SailClaimAudit")


def fresh_bls_fp12_inverse_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_INVERSE, bls_fp12_inverse_checks(),
                        "BlsFp12Inverse", "test_bls_fp12_inverse_linked_images.py",
                        "Proofs.BlsFp12Inverse.SailClaimAudit")


def fresh_bls_fp12_mul_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_MUL, bls_fp12_mul_checks(),
                        "BlsFp12MulStandard", "test_bls_fp12_mul_standard_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp12_cyclotomic_square_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_CYCLOTOMIC_SQUARE, bls_fp12_cyclotomic_square_checks(),
                        "BlsFp12CyclotomicSquareStandard", "test_bls_fp12_cyclotomic_square_standard_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp12_mul_line_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_MUL_LINE, bls_fp12_mul_line_checks(),
                        "BlsFp12MulLineStandard", "test_bls_fp12_mul_line_standard_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_final_exponentiation_replay(root, build, support, *, replay=True):
    fresh_profile_replay(root, build, support, BLS_FINAL_EXPONENTIATION, bls_final_exponentiation_checks(),
                        "BlsFinalExponentiation", "test_bls_final_exponentiation_linked_images.py",
                        "Proofs.BlsFinalExponentiation.SailClaimAudit", replay=replay)


def fresh_kzg_interpolate_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_INTERPOLATE, kzg_interpolate_checks(),
                        "KzgInterpolate", "test_kzg_interpolate_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_compute_verify_cell_kzg_proof_batch_challenge_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE, kzg_compute_verify_cell_kzg_proof_batch_challenge_checks(),
                        "KzgComputeVerifyCellKzgProofBatchChallenge", "test_kzg_compute_verify_cell_kzg_proof_batch_challenge_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_compute_challenge_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_CHALLENGE, kzg_compute_challenge_checks(),
                        "KzgComputeChallenge", "test_kzg_compute_challenge_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_compute_blob_kzg_proof_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_BLOB_KZG_PROOF, kzg_compute_blob_kzg_proof_checks(),
                        "KzgComputeBlobKzgProof", "test_kzg_compute_blob_kzg_proof_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_compute_kzg_proof_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_KZG_PROOF, kzg_compute_kzg_proof_checks(),
                        "KzgComputeKzgProof", "test_kzg_compute_kzg_proof_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_blob_to_kzg_commitment_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_BLOB_TO_KZG_COMMITMENT, kzg_blob_to_kzg_commitment_checks(),
                        "KzgBlobToKzgCommitment", "test_kzg_blob_to_kzg_commitment_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_compute_cells_and_kzg_proofs_replay(root, build, support, *, replay=True):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_CELLS_AND_KZG_PROOFS, kzg_compute_cells_and_kzg_proofs_checks(),
                        "KzgComputeCellsAndKzgProofs", "test_kzg_compute_cells_and_kzg_proofs_linked_mutations.py",
                        "Proofs.SailClaimAudit", replay=replay)


def fresh_kzg_compute_cells_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COMPUTE_CELLS, kzg_compute_cells_checks(),
                        "KzgComputeCells", "test_kzg_compute_cells_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_extended_cells_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_EXTENDED_CELLS, kzg_extended_cells_checks(),
                        "KzgExtendedCells", "test_kzg_extended_cells_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_coset_fft_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_COSET_FFT, kzg_coset_fft_checks(),
                        "KzgCosetFft", "test_kzg_coset_fft_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_eval_to_coeff_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_EVAL_TO_COEFF, kzg_eval_to_coeff_checks(),
                        "KzgEvalToCoeff", "test_kzg_eval_to_coeff_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_g1_lincomb_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_G1_LINCOMB, kzg_g1_lincomb_checks(),
                        "KzgG1Lincomb", "test_kzg_g1_lincomb_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_g1_fft_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_G1_FFT, kzg_g1_fft_checks(),
                        "KzgG1Fft", "test_kzg_g1_fft_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_fft_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_FFT, kzg_fft_checks(),
                        "KzgFft", "test_kzg_fft_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_fk20_replay(root, build, support, *, replay=True):
    fresh_profile_replay(root, build, support, KZG_FK20, kzg_fk20_checks(),
                        "KzgFk20", "test_kzg_fk20_linked_mutations.py",
                        "Proofs.SailClaimAudit", replay=replay)


def fresh_kzg_proof_impl_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_PROOF_IMPL, kzg_proof_impl_checks(),
                        "KzgProofImpl", "test_kzg_proof_impl_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_evaluate_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_EVALUATE, kzg_evaluate_checks(),
                        "KzgEvaluate", "test_kzg_evaluate_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_quotient_in_domain_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_QUOTIENT_IN_DOMAIN, kzg_quotient_in_domain_checks(),
                        "KzgQuotientInDomain", "test_kzg_quotient_in_domain_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_kzg_batch_inverse_replay(root, build, support):
    fresh_profile_replay(root, build, support, KZG_BATCH_INVERSE, kzg_batch_inverse_checks(),
                        "KzgBatchInverse", "test_kzg_batch_inverse_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_key_cache_fill_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_KEY_CACHE_FILL, bls_key_cache_fill_checks(),
                        "BlsKeyCacheFill", "test_bls_key_cache_fill_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_eth_aggregate_pubkeys_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_ETH_AGGREGATE_PUBKEYS, bls_eth_aggregate_pubkeys_checks(),
                        "BlsEthAggregatePubkeys", "test_bls_eth_aggregate_pubkeys_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_aggregate_keys_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_AGGREGATE_KEYS, bls_aggregate_keys_checks(),
                        "BlsAggregateKeys", "test_bls_aggregate_keys_linked_mutations.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_sk_to_pk_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_SK_TO_PK, bls_sk_to_pk_checks(),
                        "BlsSkToPk", "test_bls_sk_to_pk_linked_mutations.py",
                        "Proofs.BlsSkToPk.SailClaimAudit")


def fresh_bls_iso_map_g2_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_ISO_MAP_G2, bls_iso_map_g2_checks(),
                        "BlsIsoMapG2", "test_bls_iso_map_g2_linked_images.py",
                        "Proofs.BlsIsoMapG2.SailClaimAudit")


def fresh_bls_swu_g_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_SWU_G, bls_swu_g_checks(),
                        "BlsSwuG", "test_bls_swu_g_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp12_cyclotomic_pow_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_CYCLOTOMIC_POW, bls_fp12_cyclotomic_pow_checks(),
                        "BlsFp12CyclotomicPow", "test_bls_fp12_cyclotomic_pow_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp12_frobenius_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP12_FROBENIUS, bls_fp12_frobenius_checks(),
                        "BlsFp12Frobenius", "test_bls_fp12_frobenius_linked_images.py",
                        "Proofs.SailClaimAudit")


def fresh_bls_fp12_square_replay(root, build, support, *, replay=True):
    fresh_profile_replay(root, build, support, BLS_FP12_SQUARE, bls_fp12_square_checks(),
                        "BlsFp12Square", "test_bls_fp12_square_linked_images.py",
                        "Proofs.SailClaimAudit", replay=replay)


def fresh_bls_fp6_mul_replay(root, build, support):
    fresh_profile_replay(root, build, support, BLS_FP6_MUL, bls_fp6_mul_checks(),
                        "BlsFp6MulStandard", "test_bls_fp6_mul_linked_images.py",
                        "Proofs.SailClaimAudit")


def replay_key_cache_fill(root, suite, lean, result, checks, proof):
    """Replay all seven audited declarations in three fresh kernels, one per ISA."""
    fpcr = re.findall(r"^FPCR FRAME PASS ([\w.]+):", result.decode(), re.M)
    if fpcr != checks["arm64_fpcr_replayed"]:
        raise ValueError("BLS key cache fill FPCR audit differs")
    groups = {
        "ARM64": "Proofs.BlsKeyCacheFill.ARMFPCR",
        "X86_64": "Proofs.BlsKeyCacheFill.X86Equal",
        "RISCV64": "Proofs.BlsKeyCacheFill.RISCVEqual",
    }
    claims = {isa: sorted(n for n in proof.theorems if isa in n.split(".")) for isa in groups}
    if ([len(claims[isa]) for isa in groups] != [1, 1, 1] or
            set().union(*claims.values()) != set(proof.theorems)):
        raise ValueError("BLS key cache fill requires exactly three equality declarations")
    serial = re.findall(r"^SERIAL FRAME PASS ([\w.]+):", result.decode(), re.M)
    if serial != [checks["riscv64_serial_replayed"]]:
        raise ValueError("BLS key cache fill serial frame audit differs")
    claims["ARM64"].extend(fpcr)
    claims["RISCV64"].extend(serial)

    def replay(isa):
        subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", groups[isa], *claims[isa]],
                       cwd=root, check=True)

    workers = max(1, min(3, int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "1"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(replay, groups))


def replay_eth_aggregate_pubkeys(root, suite, lean, result, checks, proof):
    """Replay all seven audited declarations in three fresh kernels, one per ISA."""
    fpcr = re.findall(r"^FPCR FRAME PASS ([\w.]+):", result.decode(), re.M)
    if fpcr != checks["arm64_fpcr_replayed"]:
        raise ValueError("BLS compressed public key aggregation FPCR audit differs")
    groups = {
        "ARM64": "Proofs.BlsEthAggregatePubkeys.ARMFPCR",
        "X86_64": "Proofs.BlsEthAggregatePubkeys.X86Equal",
        "RISCV64": "Proofs.BlsEthAggregatePubkeys.RISCVEqual",
    }
    claims = {isa: sorted(n for n in proof.theorems if isa in n.split(".")) for isa in groups}
    if ([len(claims[isa]) for isa in groups] != [1, 1, 1] or
            set().union(*claims.values()) != set(proof.theorems)):
        raise ValueError("BLS compressed public key aggregation requires exactly three equality declarations")
    serial = re.findall(r"^SERIAL FRAME PASS ([\w.]+):", result.decode(), re.M)
    if serial != [checks["riscv64_serial_replayed"]]:
        raise ValueError("BLS compressed public key aggregation serial frame audit differs")
    claims["ARM64"].extend(fpcr)
    claims["RISCV64"].extend(serial)

    def replay(isa):
        subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", groups[isa], *claims[isa]],
                       cwd=root, check=True)

    workers = max(1, min(3, int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "1"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(replay, groups))


def replay_aggregate_keys(root, suite, lean, result, checks, proof):
    """Replay all seven audited declarations in three fresh kernels, one per ISA."""
    fpcr = re.findall(r"^FPCR FRAME PASS ([\w.]+):", result.decode(), re.M)
    if fpcr != checks["arm64_fpcr_replayed"]:
        raise ValueError("BLS public key aggregation FPCR audit differs")
    groups = {
        "ARM64": "Proofs.BlsAggregateKeys.ARMFPCR",
        "X86_64": "Proofs.BlsAggregateKeys.X86Equal",
        "RISCV64": "Proofs.BlsAggregateKeys.RISCVEqual",
    }
    claims = {isa: sorted(n for n in proof.theorems if isa in n.split(".")) for isa in groups}
    if ([len(claims[isa]) for isa in groups] != [1, 1, 1] or
            set().union(*claims.values()) != set(proof.theorems)):
        raise ValueError("BLS public key aggregation requires exactly three equality declarations")
    serial = re.findall(r"^SERIAL FRAME PASS ([\w.]+):", result.decode(), re.M)
    if serial != [checks["riscv64_serial_replayed"]]:
        raise ValueError("BLS public key aggregation serial frame audit differs")
    claims["ARM64"].extend(fpcr)
    claims["RISCV64"].extend(serial)

    def replay(isa):
        subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", groups[isa], *claims[isa]],
                       cwd=root, check=True)

    workers = max(1, min(3, int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "1"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(replay, groups))


def replay_sk_to_pk(root, suite, lean, result, checks, proof):
    """Replay all seven audited declarations in three fresh kernels, one per ISA."""
    fpcr = re.findall(r"^FPCR FRAME PASS ([\w.]+):", result.decode(), re.M)
    if fpcr != checks["arm64_fpcr_replayed"]:
        raise ValueError("BLS public key derivation FPCR audit differs")
    groups = {
        "ARM64": "Proofs.BlsSkToPk.ARMFPCR",
        "X86_64": "Proofs.BlsSkToPkEqual",
        "RISCV64": "Proofs.BlsSkToPk.RISCVEqual",
    }
    claims = {isa: sorted(n for n in proof.theorems if isa in n.split(".")) for isa in groups}
    if ([len(claims[isa]) for isa in groups] != [1, 2, 1] or
            set().union(*claims.values()) != set(proof.theorems)):
        raise ValueError("BLS public key derivation requires exactly four equality declarations")
    claims["ARM64"].extend(fpcr)

    def replay(isa):
        subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", groups[isa], *claims[isa]],
                       cwd=root, check=True)

    workers = max(1, min(3, int(os.getenv("ASM_CRYPTO_REPLAY_JOBS", "1"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(replay, groups))


def fresh_profile_replay(root, build, support, proof, checks, statement, mutation_test, sail_audit, *, replay=True):
    """Replay the registered equality declarations and FPCR frame in separate kernels."""
    if support.get("replay_origin") is not None:
        raise ValueError(f"{proof.name} requires fresh replay")
    module = "Proofs." + proof.namespace.replace(".", "")
    equal = f"Proofs.{proof.module}"
    suite = ROOT / "tests/runner/lean"
    audit_name = "Check" + ("P256ECDH" if proof.name == "p256-ecdh" else proof.name.title().replace("-", "")) + ".lean"
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    frame_modules = [f"+{module}.ARMFPCR:olean"] if proof.name in {"kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk"} else []
    subprocess.run(["lake", "build", f"+{equal}:olean", f"+{sail_audit}:olean", *frame_modules],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    subprocess.run([*lean, *(["--trust=0"] if proof.name in {"p256-ecdh", "p256-point-load", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul"} else []),
                    suite / f"Expected{statement}.lean"], cwd=root, check=True)
    with TemporaryDirectory(prefix=f"{proof.name}-replay-") as scratch:
        audit = Path(scratch) / "axioms.log"
        result = subprocess.check_output([*lean, suite / audit_name], cwd=root)
        audit.write_bytes(result)
        audited = set(re.findall(rb"AXIOMS PASS ([\w.]+):", result))
        if audited != {name.encode() for name in proof.theorems}:
            raise ValueError(f"{proof.name} fresh axiom audit differs")
        if proof.name == "bls-key-cache-fill":
            replay_key_cache_fill(root, suite, lean, result, checks, proof)
        elif proof.name == "bls-eth-aggregate-pubkeys":
            replay_eth_aggregate_pubkeys(root, suite, lean, result, checks, proof)
        elif proof.name == "bls-aggregate-keys":
            replay_aggregate_keys(root, suite, lean, result, checks, proof)
        elif proof.name == "bls-sk-to-pk":
            replay_sk_to_pk(root, suite, lean, result, checks, proof)
        else:
            args = ["--lean-thread-stack-kb", "400000"]
            for isa, suffix in (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual")):
                if proof.name in {"bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul"}:
                    image = {"ARM64": f"{module}.ARMAmbient", "RISCV64": f"{module}.RISCVAmbient",
                             "X86_64": equal}[isa]
                    args.extend(("--isa-module", isa, image))
                    continue
                if proof.name == "bls-fp2-sqrt" and isa != "ARM64":
                    suffix = isa + "Equal"
                args.extend(("--isa-module", isa, f"{module}.{suffix}"))
            # Replay helper resolves its Lean driver relative to the candidate root.
            if replay:
                subprocess.run([sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                                equal, audit, *args], cwd=root, check=True)
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", f"{module}.ARMEqual" if proof.name == "bls-fp2-mul" else f"{module}.ARMFPCR",
                                *checks["arm64_fpcr_replayed"]], cwd=root, check=True)
        if proof.name == "p256-ecdh":
            from p256_key_evidence import fresh
            fresh(root, suite.parent, build, build / "verification", proof, lean)
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateP256ECDH.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != P256_ECDH_VECTOR_DIGEST:
                raise ValueError("Regenerated ECDH cases differ")
        if proof.name == "p256-point-load":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateP256PointLoad.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != P256_POINT_LOAD_VECTOR_DIGEST:
                raise ValueError("Regenerated SEC 1 cases differ")
        if proof.name == "bls-fp2-sqrt":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp2Sqrt.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP2_SQRT_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib square root cases differ")
        if proof.name == "bls-g1-add-affine":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsG1AddAffine.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_G1_ADD_AFFINE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib mixed-addition cases differ")
        if proof.name == "bls-fp6-inverse":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp6Inverse.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP6_INVERSE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp6 inversion cases differ")
        if proof.name == "bls-fp12-inverse":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12Inverse.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_INVERSE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 inversion cases differ")
        if proof.name == "bls-fp12-mul":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12Mul.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_MUL_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 multiplication cases differ")
        if proof.name == "bls-fp12-cyclotomic-square":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12CyclotomicSquare.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_CYCLOTOMIC_SQUARE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 cyclotomic squaring cases differ")
        if proof.name == "bls-fp12-mul-line":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12MulLine.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_MUL_LINE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 sparse line multiplication cases differ")
        if proof.name == "bls-final-exponentiation":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFinalExponentiation.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FINAL_EXPONENTIATION_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 final exponentiation cases differ")
        if proof.name == "kzg-interpolate":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgInterpolateVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_INTERPOLATE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib interpolation cases differ")
        if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeVerifyCellKzgProofBatchChallengeVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib cell batch challenge cases differ")
        if proof.name == "kzg-compute-challenge":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeChallengeVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_CHALLENGE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib compute challenge cases differ")
        if proof.name == "kzg-compute-blob-kzg-proof":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeBlobKzgProofVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_BLOB_KZG_PROOF_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib blob proof cases differ")
        if proof.name == "kzg-compute-kzg-proof":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeKzgProofVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_KZG_PROOF_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib point proof cases differ")
        if proof.name == "kzg-blob-to-kzg-commitment":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgBlobToKzgCommitmentVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_BLOB_TO_KZG_COMMITMENT_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib blob commitment cases differ")
        if proof.name == "kzg-compute-cells-and-kzg-proofs":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeCellsAndKzgProofsVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_CELLS_AND_KZG_PROOFS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib compute cells and KZG proofs cases differ")
        if proof.name == "kzg-compute-cells":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgComputeCellsVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COMPUTE_CELLS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib compute cells cases differ")
        if proof.name == "kzg-extended-cells":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgExtendedCellsVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_EXTENDED_CELLS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib extended cells cases differ")
        if proof.name == "kzg-coset-fft":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgCosetFftVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_COSET_FFT_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib coset FFT cases differ")
        if proof.name == "kzg-eval-to-coeff":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgEvalToCoeffVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_EVAL_TO_COEFF_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib evaluation to coefficients cases differ")
        if proof.name == "kzg-g1-lincomb":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgG1LincombVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_G1_LINCOMB_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib G1 linear combination cases differ")
        if proof.name == "kzg-g1-fft":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgG1FftVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_G1_FFT_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib G1 FFT cases differ")
        if proof.name == "kzg-fft":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgFftVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_FFT_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib FFT cases differ")
        if proof.name == "kzg-fk20":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgFk20Vectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_FK20_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib FK20 cases differ")
        if proof.name == "kzg-proof-impl":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgProofImplVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_PROOF_IMPL_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib proof implementation cases differ")
        if proof.name == "kzg-evaluate":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgEvaluateVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_EVALUATE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib evaluation cases differ")
        if proof.name == "kzg-quotient-in-domain":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgQuotientInDomainVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_QUOTIENT_IN_DOMAIN_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib in-domain quotient cases differ")
        if proof.name == "kzg-batch-inverse":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "KzgBatchInverseVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != KZG_BATCH_INVERSE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib batch inverse cases differ")
        if proof.name == "bls-key-cache-fill":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "BlsKeyCacheFillVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != BLS_KEY_CACHE_FILL_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib key cache fill cases differ")
        if proof.name == "bls-eth-aggregate-pubkeys":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "BlsEthAggregatePubkeysVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != BLS_ETH_AGGREGATE_PUBKEYS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib compressed public key aggregation cases differ")
        if proof.name == "bls-aggregate-keys":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "BlsAggregateKeysVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != BLS_AGGREGATE_KEYS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib public key aggregation cases differ")
        if proof.name == "bls-sk-to-pk":
            generated = Path(scratch) / "vectors.bin"
            subprocess.run([*lean, "--run", suite / "BlsSkToPkVectors.lean", generated], cwd=root, check=True)
            if hashlib.sha256(generated.read_bytes()).hexdigest() != BLS_SK_TO_PK_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib public key derivation cases differ")
        if proof.name == "bls-iso-map-g2":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsIsoMapG2.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_ISO_MAP_G2_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib G2 isogeny cases differ")
        if proof.name == "bls-swu-g":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsSwuG.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_SWU_G_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib SWU polynomial cases differ")
        if proof.name == "bls-fp12-cyclotomic-pow":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12CyclotomicPow.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_CYCLOTOMIC_POW_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 cyclotomic exponentiation cases differ")
        if proof.name == "bls-fp12-frobenius":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12Frobenius.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_FROBENIUS_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 Frobenius cases differ")
        if proof.name == "bls-fp12-square":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp12Square.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP12_SQUARE_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp12 squaring cases differ")
        if proof.name == "bls-fp6-mul":
            generated = subprocess.check_output([*lean, "--run", suite / "GenerateBlsFp6Mul.lean"], cwd=root)
            if hashlib.sha256(generated).hexdigest() != BLS_FP6_MUL_VECTOR_DIGEST:
                raise ValueError("Regenerated EthLib Fp6 multiplication cases differ")
        mutation_args = ["--source-root", root.resolve()] if proof.name in {"bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load"} else []
        mutations = subprocess.check_output([
            sys.executable, "-I", ROOT / "tests/runner" / mutation_test,
            "--build", build.resolve(), *mutation_args], cwd=root, text=True)
        if sorted(mutations.splitlines()) != checks["linked_mutations"]:
            raise ValueError(f"{proof.name} fresh mutation checks differ")


def fresh_kzg_shift_vals_replay(root, build, selected_statement, support, *, replay_native):
    """Elaborate the external statement and replay the exact linked claims in fresh kernels."""
    if support.get("replay_origin") is not None:
        raise ValueError("KZG shift values requires fresh replay")
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", "+Proofs.KzgShiftVals:olean", "+Proofs.SailClaimAudit:olean"],
                   cwd=root, check=True)
    proof = KZG_SHIFT_VALS
    suite = ROOT / "tests/runner/lean"
    lean = ["lake", "env", "lean", "--tstack=400000"]
    with TemporaryDirectory(prefix="kzg-shift-vals-replay-") as scratch:
        chosen = Path(scratch) / "ExpectedKzgShiftVals.lean"
        chosen.write_text(selected_statement, encoding="utf-8")
        subprocess.run([*lean, chosen], cwd=root, check=True)
        subprocess.run([*lean, "lean/Proofs/KzgShiftVals/Vectors.lean"], cwd=root, check=True)
        audit = subprocess.check_output([*lean, suite / "CheckKzgShiftVals.lean"], cwd=root, text=True)
        found = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", audit, re.M)
        sail, = (name for name in proof.theorems if ".RISCV64." in name)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if (len(found) != len(proof.theorems) or {name for name, _ in found} != proof.theorems or
                any(set(axioms.split(", ")) != allowed for _, axioms in found) or
                re.findall(r"^SAIL CLAIM PASS ([\w.]+)$", audit, re.M) != [sail]):
            raise ValueError("KZG shift values fresh equality or Sail audit differs")
        log = Path(scratch) / "axioms.log"
        log.write_text(audit, encoding="utf-8")
        modules = [argument for isa, suffix in
                   (("ARM64", "ARMEqual"), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual"))
                   for argument in ("--isa-module", isa, f"Proofs.KzgShiftVals.{suffix}")]
        subprocess.run([sys.executable, "-I", ROOT / "tests/runner/replay_audited_proofs.py",
                        "Proofs.KzgShiftVals", log, "--lean-thread-stack-kb", "400000", *modules],
                       cwd=root, check=True)
        bridge = subprocess.check_output([*lean, suite / "CheckKzgShiftValsBridge.lean"], cwd=root, text=True)
        validate_kzg_shift_vals_bridge_audit(bridge)
        for module, name in KZG_SHIFT_VALS_BRIDGE:
            subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", module, name], cwd=root, check=True)
    mutations = subprocess.check_output([
        sys.executable, "-I", ROOT / "tests/runner/test_kzg_shift_vals_linked_mutations.py",
        "--build", build.resolve()], cwd=root, text=True)
    if sorted(mutations.splitlines()) != kzg_shift_vals_checks()["linked_mutations"]:
        raise ValueError("KZG shift values fresh linked mutations differ")
    if replay_native:
        direct = subprocess.check_output([
            sys.executable, "-I", ROOT / "tests/runner/test_kzg_shift_vals_native.py",
            "--build", build.resolve()], cwd=root, text=True)
        expected = [line for profile in kzg_shift_vals_checks()["native_profiles"]
                    for line in (profile, "PASS 78 direct KZG shift vectors, page guards and ABI")]
        if direct.splitlines() != expected:
            raise ValueError("KZG shift values fresh direct ABI evidence differs")


def fresh_kzg_scalar_replay(root, build, selected_statement, reported, proof, native_evidence=None):
    """Re-elaborate the selected statement and replay each audited root."""
    # Canonicalization and bit reversal use an Equal umbrella for the build.
    # Their vector, audit and per-ISA files live under the base name.
    stem = proof.module.removesuffix("Equal")
    if reported.get("replay_origin") is not None:
        raise ValueError("KZG scalar proofs require fresh replay")
    suite = ROOT / "tests/runner/lean"
    if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file() and os.getenv("GITHUB_ACTIONS"):
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if not (root / ".lake/packages/mathlib").is_dir() and os.getenv("GITHUB_ACTIONS"):
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", f"+Proofs.{proof.module}:olean", "+Proofs.SailClaimAudit:olean"],
                   cwd=root, check=True)
    with TemporaryDirectory(prefix=f"{proof.name}-replay-") as scratch:
        output = Path(scratch)
        statement = output / f"Expected{stem}.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        lean = ["lake", "env", "lean", "--tstack=400000"]
        if proof.name in {"kzg-challenge", "kzg-cell-challenge"}:
            lean.append("--trust=0")
        vectors = (root / f"lean/Proofs/{stem}/Vectors.lean"
                   if proof.name in {"kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly"} else suite / f"{stem}Vectors.lean")
        checks = (("typed", statement),) if proof.name == "kzg-domain" else (("typed", statement), ("vectors", vectors))
        for label, source in checks:
            args = ["--run"] if label == "vectors" and proof.name == "kzg-cell-indices" else []
            with (output / f"{proof.name}-{label}.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, *args, source], cwd=root, stdout=log, check=True)
        if proof.name in {"kzg-cell-indices", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge"}:
            artifacts = proof.check_artifacts(build, "llvm-nm", root)
            (output / f"{proof.name}-artifacts.json").write_bytes(raw_json(artifacts))
        audit = output / f"{proof.name}-axioms.log"
        with audit.open("w", encoding="utf-8") as log:
            subprocess.run([*lean, suite / f"Check{stem}.lean"], cwd=root, stdout=log, check=True)
        with (output / f"{proof.name}-kernel.log").open("w", encoding="utf-8") as log:
            if proof.name == "kzg-cell-indices":
                modules = (("ARM64", "ARM64Baseline"), ("X86_64", "X86Baseline"), ("RISCV64", "RISCV64Baseline"))
            elif proof.name == "kzg-fr-inverse":
                modules = (("ARM64", "ARMQualified"), ("X86_64", "X86Qualified"),
                           ("RISCV64", "RISCVQualified"))
            elif proof.name == "kzg-bit-reversal":
                modules = (("ARM64", "ARM64Equal"), ("X86_64", "X86Equal"), ("RISCV64", "RISCV64Equal"))
            elif proof.name in {"kzg-roots-of-unity", "kzg-domain"}:
                modules = (("ARM64", "Qualified.ARMEqual"), ("X86_64", "Qualified.X86Equal"),
                           ("RISCV64", "Qualified.RISCVEqual"))
            else:
                arm = "ARMQualified" if proof.name == "kzg-fr-pow" else "ARMEqual"
                modules = (("ARM64", arm), ("X86_64", "X86Equal"), ("RISCV64", "RISCVEqual"))
            if proof.name in {"kzg-challenge", "kzg-cell-challenge"}:
                from kzg_challenge_replay import replay
                replay(root, suite, audit, log, stem)
            else:
                def run_module(entry):
                    isa, module = entry
                    claim, = (name for name in proof.theorems if isa in name.split("."))
                    return subprocess.run([*lean, "--run", suite / "ReplayEqual.lean",
                                           f"Proofs.{stem}.{module}", claim],
                                          cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                          check=True, text=True).stdout

                # Preserve registration order in evidence, including on parallel workers.
                workers = min(len(modules), int(os.environ.get("KZG_REPLAY_JOBS", "1")))
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    log.writelines(pool.map(run_module, modules))
        if proof.name == "kzg-cell-indices":
            prefix = "kzg-cell-indices"
            for label in ("direct", "production"):
                log = f"{prefix}-{label}.log"
                (output / log).write_bytes((native_evidence / log).read_bytes())
            with (output / f"{prefix}-mutations.log").open("w", encoding="utf-8") as log:
                subprocess.run([sys.executable, "-I", ROOT / "tests/runner/test_kzg_cell_indices_linked_mutations.py",
                                "--build", build.resolve()], cwd=root, stdout=log, check=True)
            with (output / f"{prefix}-bridge-axioms.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, suite / "CheckKzgCellIndicesBridge.lean"], cwd=root, stdout=log, check=True)
            with (output / f"{prefix}-bridge-kernel.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", "Reference.KzgCellIndices",
                                *KZG_CELL_INDICES_BRIDGE],
                               cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
        if proof.name == "kzg-blob-to-poly":
            prefix = "kzg-blob-to-poly"
            (output / f"{prefix}-native.log").write_bytes((native_evidence / f"{prefix}-native.log").read_bytes())
            with (output / f"{prefix}-mutations.log").open("w", encoding="utf-8") as log:
                subprocess.run([sys.executable, "-I",
                                root / "tests/runner/test_kzg_blob_to_poly_linked_mutations.py",
                                "--build", build], cwd=root, stdout=log, check=True)
        if proof.name == "kzg-bit-reversal":
            prefix = "kzg-bit-reversal"
            (output / f"{prefix}-native.log").write_bytes(
                (native_evidence / f"{prefix}-native.log").read_bytes())
            with (output / f"{prefix}-bridge-axioms.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, suite / "CheckKzgBitReversalBridge.lean"], cwd=root, stdout=log, check=True)
            with (output / f"{prefix}-bridge-kernel.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean", "Proofs.KzgBitReversal.EthLib",
                                *KZG_BIT_REVERSAL_BRIDGE],
                               cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
        if proof.name == "kzg-domain":
            prefix = "kzg-domain"
            vectors = output / "kzg-domain-montgomery.bin"
            subprocess.run([*lean, "--run", suite / "KzgDomainExpectedVectors.lean", vectors], cwd=root, check=True)
            (output / f"{prefix}-vectors.log").write_text(f"{sha256(vectors.read_bytes())}  {vectors.name}\n")
            with (output / f"{prefix}-mutations.log").open("w", encoding="utf-8") as log:
                subprocess.run(["python3", "-I", ROOT / "tests/runner/test_kzg_domain_linked_mutations.py",
                                "--build", build.resolve()], cwd=root, stdout=log, check=True)
            (output / f"{prefix}-native.log").write_bytes(
                (native_evidence / f"{prefix}-native.log").read_bytes())
            with (output / f"{prefix}-bridge-axioms.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, suite / "CheckKzgDomainBridge.lean"], cwd=root, stdout=log, check=True)
            with (output / f"{prefix}-bridge-kernel.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean",
                                "Proofs.KzgDomain.Qualified.EthLib", *KZG_DOMAIN_BRIDGE],
                               cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
            with (output / f"{prefix}-fpcr-kernel.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, "--run", suite / "ReplayEqual.lean",
                                "Proofs.KzgDomain.Qualified.ARMEqual", KZG_DOMAIN_FPCR],
                               cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
        if evidence(root, build, output, proof) != reported:
            raise ValueError("KZG scalar supporting evidence differs from independent fresh checks")


EXPAND_BRIDGE_CLAIMS = (
    "Crypto.Ed25519.Expand.sha512_seed",
    "Crypto.Ed25519.Expand.rfc_agrees",
)


def expand_bridge_checks(root):
    binding = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_expand_equal"]
    return {
        "rfc8032": binding["reference"],
        "rfc8032_axiom_audit": list(EXPAND_BRIDGE_CLAIMS),
        "rfc8032_kernel_replay": "fresh kernel; successful exit",
        "arm64_fpcr_audit": "Crypto.Ed25519.Expand.ARM64.ed25519_expand.equal",
    }


def validate_expand_audits(output, *, replay):
    proof = ED25519_EXPAND
    axioms = {"propext", "Classical.choice", "Quot.sound"}

    def audited(path, claims, exact):
        text = path.read_text()
        found = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", text, re.MULTILINE)
        if len(found) != len(claims) or {name for name, _ in found} != set(claims):
            raise ValueError(f"Ed25519 Expand claim audit differs in {path.name}")
        for _, declared in found:
            used = set(filter(None, declared.split(", ")))
            if not used <= axioms or (exact and used != axioms):
                raise ValueError(f"Ed25519 Expand has unexpected axioms in {path.name}")
        return text

    def replayed(path, claims, separate):
        text = path.read_text()
        found = re.findall(r"^KERNEL PASS ([\w.]+)$", text, re.MULTILINE)
        if len(found) != len(claims) or set(found) != set(claims):
            raise ValueError(f"Ed25519 Expand kernel audit differs in {path.name}")
        header_count = len(claims) if separate else 1
        total = 1 if separate else len(claims)
        header = f"Replaying {total} audited declarations and their dependencies in a fresh kernel"
        if text.splitlines().count(header) != header_count:
            raise ValueError(f"Ed25519 Expand fresh-kernel count differs in {path.name}")

    if (output / "ed25519-expand-typed.log").read_bytes():
        raise ValueError("Ed25519 Expand typed statement must elaborate cleanly")
    text = audited(output / "ed25519-expand-axioms.log", proof.theorems, True)
    for marker, claim in [
        ("SAIL CLAIM PASS", "Crypto.Ed25519.Expand.RISCV64.ed25519_expand.equal"),
        ("FPCR CLAIM PASS", "Crypto.Ed25519.Expand.ARM64.ed25519_expand.equal"),
    ]:
        if re.findall(rf"^{marker} (.*)$", text, re.MULTILINE) != [claim]:
            raise ValueError(f"Ed25519 Expand lacks the positive {marker} audit")
    audited(output / "ed25519-expand-bridge-axioms.log", EXPAND_BRIDGE_CLAIMS, False)
    if replay:
        replayed(output / "ed25519-expand-kernel.log", proof.theorems, True)
        replayed(output / "ed25519-expand-bridge-kernel.log", EXPAND_BRIDGE_CLAIMS, False)


def fresh_ed25519_expand_audit(root, selected_statement, *, replay):
    suite = ROOT / "tests/runner/lean"
    if replay:
        if not (root / "lean/Imports/sail-riscv-lean/README.md").is_file() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
        if not (root / ".lake/packages/mathlib").is_dir() and os.getenv("GITHUB_ACTIONS"):
            subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
        subprocess.run(["lake", "build", "+Proofs.Ed25519Expand.AllEqual:olean", "+Proofs.SailClaimAudit:olean"],
                       cwd=root, check=True)
    with TemporaryDirectory(prefix="ed25519-expand-replay-") as scratch:
        out = Path(scratch)
        statement = out / "ExpectedEd25519Expand.lean"
        statement.write_text(selected_statement, encoding="utf-8")
        lean = ["lake", "env", "lean"]
        for kind, file in [
            ("typed", statement),
            ("axioms", suite / "CheckEd25519Expand.lean"),
            ("bridge-axioms", suite / "CheckEd25519ExpandBridge.lean"),
        ]:
            with (out / f"ed25519-expand-{kind}.log").open("w", encoding="utf-8") as log:
                subprocess.run([*lean, file], cwd=root, stdout=log, check=True)
        if replay:
            runner = ROOT / "tests/runner/replay_audited_proofs.py"
            for group, module, selection in [
                ("", "AllEqual", ["--isa-module", "ARM64", "Proofs.Ed25519Expand.ARM64Equal",
                    "--isa-module", "X86_64", "Proofs.Ed25519Expand.X86Equal",
                    "--isa-module", "RISCV64", "Proofs.Ed25519Expand.RISCV64Equal"]),
                ("bridge-", "ReferenceBridge", []),
            ]:
                with (out / f"ed25519-expand-{group}kernel.log").open("w", encoding="utf-8") as log:
                    subprocess.run([sys.executable, "-I", runner, f"Proofs.Ed25519Expand.{module}",
                                    out / f"ed25519-expand-{group}axioms.log", *selection],
                                   cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
        validate_expand_audits(out, replay=replay)


def keccak_claim_audits():
    return {
        "arm64_fpcr_audit": "Crypto.Keccak256.ARM64.keccak256.equal",
        "rv64_sail_audit": "Crypto.Keccak256.RISCV64.keccak256.equal",
    }


def point_add_bridge_evidence(output):
    axiom_log = (output / "p256-point-add-ethlib-axioms.log").read_text()
    kernel_log = (output / "p256-point-add-ethlib-kernel.log").read_text()
    audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", axiom_log)
    replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel_log, re.MULTILINE)
    if len(audited) != len(P256_POINT_ADD_BRIDGE) or set(audited) != P256_POINT_ADD_BRIDGE:
        raise ValueError("p256-point-add EthLib bridge axiom audit differs")
    if len(replayed) != len(P256_POINT_ADD_BRIDGE) or set(replayed) != P256_POINT_ADD_BRIDGE:
        raise ValueError("p256-point-add EthLib bridge kernel replay differs")
    return point_add_bridge_checks()


def point_mul_bridge_evidence(output):
    axiom_log = (output / "p256-point-mul-ethlib-axioms.log").read_text()
    kernel_log = (output / "p256-point-mul-ethlib-kernel.log").read_text()
    audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", axiom_log)
    replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel_log, re.MULTILINE)
    if len(audited) != len(P256_POINT_MUL_BRIDGE) or set(audited) != P256_POINT_MUL_BRIDGE:
        raise ValueError("p256-point-mul EthLib bridge axiom audit differs")
    if len(replayed) != len(P256_POINT_MUL_BRIDGE) or set(replayed) != P256_POINT_MUL_BRIDGE:
        raise ValueError("p256-point-mul EthLib bridge kernel replay differs")
    return point_mul_bridge_checks()


def secp_modular_logs(output, proof):
    if proof is P256_PUBLIC_KEY:
        from p256_key_evidence import validate
        return validate(output, proof)
    if isinstance(proof, P256ProjectiveProof):
        from p256_projective_evidence import validate
        return validate(output, proof)
    if proof is P256_MOD_POW or isinstance(proof, P256FieldProof):
        from p256_mod_pow_evidence import validate
        return validate(output, proof)
    if proof.name in {"p256-sign", "p256-verify"}:
        from p256_sign_evidence import validate
        return validate(output, proof)
    if proof in (SECP256K1_SIGN, SECP256K1_VERIFY):
        from secp256k1_sign_evidence import validate
        return validate(output, proof)
    if proof.name == "secp256k1-ecdh":
        reference = (output / "secp256k1-ecdh-reference.log").read_text().splitlines()
        if reference != ["512 EthLib ECDH vectors passed"]:
            raise ValueError("secp256k1 EthLib ECDH vectors differ")
    if proof.name == "secp256k1-decompress":
        reference = (output / "secp256k1-decompress-reference.log").read_text().splitlines()
        if reference != ["512 EthLib point decompression vectors passed"]:
            raise ValueError("secp256k1 EthLib point decompression vectors differ")
    if proof.name == "secp256k1-lift-x":
        reference = (output / "secp256k1-lift-x-reference.log").read_text().splitlines()
        if reference != ["512 EthLib point lift vectors passed"]:
            raise ValueError("secp256k1 EthLib point lift vectors differ")
    if proof.name == "secp256k1-public-key":
        reference = (output / "secp256k1-public-key-reference.log").read_text().splitlines()
        if reference != ["256 EthLib public key vectors passed"]:
            raise ValueError("secp256k1 EthLib key derivation vectors differ")
    count = {"secp256k1-mod-add": 24, "secp256k1-mod-sub": 7, "secp256k1-mod-mul": 47,
             "secp256k1-mod-pow": 4, "secp256k1-point-affine": 5, "secp256k1-point-double": 1, "secp256k1-point-add": 2, "secp256k1-point-mul": 5, "secp256k1-public-key": 2, "secp256k1-lift-x": 3, "secp256k1-decompress": 2, "secp256k1-ecdh": 3}[proof.name]
    cases = 512 if proof in (SECP256K1_LIFT_X, SECP256K1_DECOMPRESS, SECP256K1_ECDH) else 256 if proof in (SECP256K1_POINT_AFFINE, SECP256K1_POINT_DOUBLE, SECP256K1_POINT_ADD, SECP256K1_POINT_MUL, SECP256K1_PUBLIC_KEY, SECP256K1_LIFT_X, SECP256K1_DECOMPRESS, SECP256K1_ECDH) else 200
    stem = output / proof.name
    profiles = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
    direct = stem.with_name(stem.name + "-direct.log").read_text().splitlines()
    if direct != [f"{p}: {cases} direct ABI vectors passed" for p in profiles]:
        raise ValueError("secp256k1 direct modular arithmetic vectors differ")
    production = stem.with_name(stem.name + "-production.log").read_text().splitlines()
    if [s for s in production if s.startswith("linux-") or ".bin:" in s] != [
            s for p in profiles for s in (p, "PASS secp256k1-generated.bin: 1449 cases",
                                         "PASS ecdsa-wycheproof.bin: 234 cases")]:
        raise ValueError("secp256k1 production vectors differ")
    mutations = stem.with_name(stem.name + "-mutations.log").read_text().splitlines()
    if mutations != [f"{isa}: rejected {count} setup and {count} target mutations"
                     for isa in ("arm64", "riscv64", "x86_64")]:
        raise ValueError("secp256k1 caller mutation coverage differs")


def fresh_secp_modular(root, build, output, proof):
    """Independently restore the registered statement, audit, and replay the actual leaf."""
    op = proof.name.rsplit("-", 1)[1].capitalize()
    audit_name = f"Secp256k1Mod{op}" if op in ("Mul", "Pow") else f"Modular{op}"
    leaf = proof.module if proof in (SECP256K1_POINT_AFFINE, SECP256K1_POINT_DOUBLE, SECP256K1_POINT_ADD, SECP256K1_POINT_MUL, SECP256K1_PUBLIC_KEY, SECP256K1_LIFT_X, SECP256K1_DECOMPRESS, SECP256K1_ECDH, SECP256K1_SIGN, SECP256K1_VERIFY, P256_SIGN, P256_VERIFY) else f"Secp256k1Mod{op}"
    if proof in (SECP256K1_POINT_AFFINE, SECP256K1_POINT_DOUBLE, SECP256K1_POINT_ADD, SECP256K1_POINT_MUL, SECP256K1_PUBLIC_KEY, SECP256K1_LIFT_X, SECP256K1_DECOMPRESS, SECP256K1_ECDH, SECP256K1_SIGN, SECP256K1_VERIFY, P256_SIGN, P256_VERIFY):
        audit_name = leaf
    if proof is P256_MOD_POW:
        audit_name = leaf = "P256ModPow"
    if isinstance(proof, P256ProjectiveProof):
        audit_name = leaf = proof.module.removesuffix("Equal")
    if isinstance(proof, P256FieldProof):
        leaf = f"P256Mod{op}"
        audit_name = leaf if op == "Mul" else f"Modular{op}"
    suite = ROOT / "tests/runner"
    if os.getenv("GITHUB_ACTIONS") and not (root / "lean/Imports/sail-riscv-lean/README.md").is_file():
        subprocess.run(["git", "submodule", "update", "--init", "--recursive"], cwd=root, check=True)
    if os.getenv("GITHUB_ACTIONS") and not (root / ".lake/packages/mathlib").is_dir():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=root, check=True)
    subprocess.run(["lake", "build", f"+Proofs.{proof.module}:olean", "+Proofs.SailClaimAudit:olean"],
                   cwd=root, check=True)
    lean = ["lake", "env", "lean", "--tstack=400000"]
    if proof is P256_PUBLIC_KEY:
        from p256_key_evidence import fresh
        fresh(root, suite, build, output, proof, lean)
    elif isinstance(proof, P256ProjectiveProof):
        from p256_projective_evidence import fresh
        fresh(root, suite, build, output, proof, lean)
    subprocess.run([*lean, "--trust=0", suite / f"lean/Expected{leaf}.lean"], cwd=root, check=True)
    lines = subprocess.check_output([*lean, suite / f"lean/Check{audit_name}.lean"], cwd=root, text=True).splitlines()
    checked = [s for s in lines if s.startswith((f"AXIOMS PASS Crypto.{proof.namespace}.",
                                                 f"SAIL CLAIM PASS Crypto.{proof.namespace}."))]
    audit = output / f"{proof.name}-axioms.log"
    if checked != audit.read_text().splitlines():
        raise ValueError("fresh secp256k1 modular arithmetic audit differs")
    if proof.name in {"secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        curve = proof.name.partition("-")[0]
        records = (output / f"{curve}/{op.lower()}.bin").resolve()
        checked_vectors = subprocess.check_output([*lean, "--run", suite / f"lean/{proof.module}Vectors.lean",
                                                   records], cwd=root)
        if checked_vectors != (output / f"{proof.name}-reference.log").read_bytes():
            raise ValueError("fresh ECDSA reference results differ")
    if proof.name == "secp256k1-ecdh":
        with TemporaryDirectory(prefix="secp256k1-ecdh-") as scratch:
            records = Path(scratch) / "records"
            direct = subprocess.check_output([sys.executable, "-I", suite / "check_secp256k1_ecdh_vectors.py",
                                              "--build", build.resolve(), "--reference-input", records], cwd=root)
            reference = subprocess.check_output([*lean, "--run", suite / "lean/Secp256k1ECDHVectors.lean",
                                                 records], cwd=root)
            for name, data in (("direct", direct), ("reference", reference)):
                if data != (output / f"{proof.name}-{name}.log").read_bytes():
                    raise ValueError(f"fresh secp256k1 ECDH {name} results differ")
    if proof.name == "secp256k1-decompress":
        with TemporaryDirectory(prefix="secp256k1-decompress-") as scratch:
            records = Path(scratch) / "records"
            direct = subprocess.check_output([sys.executable, "-I", suite / "check_secp256k1_decompress_vectors.py",
                                              "--build", build.resolve(), "--reference-input", records], cwd=root)
            reference = subprocess.check_output([*lean, "--run", suite / "lean/Secp256k1DecompressVectors.lean",
                                                 records], cwd=root)
            for name, data in (("direct", direct), ("reference", reference)):
                if data != (output / f"{proof.name}-{name}.log").read_bytes():
                    raise ValueError(f"fresh secp256k1 point decompression {name} results differ")
    if proof.name == "secp256k1-lift-x":
        with TemporaryDirectory(prefix="secp256k1-lift-x-") as scratch:
            records = Path(scratch) / "records"
            direct = subprocess.check_output([sys.executable, "-I", suite / "check_secp256k1_lift_x_vectors.py",
                                              "--build", build.resolve(), "--reference-input", records], cwd=root)
            reference = subprocess.check_output([*lean, "--run", suite / "lean/Secp256k1LiftXVectors.lean",
                                                 records], cwd=root)
            for name, data in (("direct", direct), ("reference", reference)):
                if data != (output / f"{proof.name}-{name}.log").read_bytes():
                    raise ValueError(f"fresh secp256k1 point lift {name} results differ")
    if proof.name == "secp256k1-public-key":
        with TemporaryDirectory(prefix="secp256k1-public-key-") as scratch:
            records = Path(scratch) / "records"
            direct = subprocess.check_output([sys.executable, "-I", suite / "check_secp256k1_public_key_vectors.py",
                                              "--build", build.resolve(), "--reference-input", records], cwd=root)
            reference = subprocess.check_output([*lean, "--run", suite / "lean/Secp256k1PublicKeyVectors.lean",
                                                 records], cwd=root)
            for name, data in (("direct", direct), ("reference", reference)):
                if data != (output / f"{proof.name}-{name}.log").read_bytes():
                    raise ValueError(f"fresh secp256k1 public key {name} results differ")
    if isinstance(proof, P256FieldProof) or proof is P256_MOD_POW:
        records = (output / f"{proof.name}.bin").resolve()
        checked = subprocess.check_output([*lean, "--run", suite / "lean/P256ModPowRecords.lean", op.lower(), records], cwd=root)
        if checked != (output / f"{proof.name}-reference.log").read_bytes():
            raise ValueError("fresh P-256 modular arithmetic records differ")
        trace = subprocess.check_output([sys.executable, "-I", suite / "check_p256_mod_pow_trace.py",
                                         "--build", build.resolve(), "--operation", op.lower()], cwd=root)
        if trace != (output / f"{proof.name}-trace.log").read_bytes():
            raise ValueError("fresh P-256 modular arithmetic traces differ")
        subprocess.run(["lake", "env", "leanchecker", "--fresh", f"Proofs.{proof.module}"], cwd=root, check=True)
    module = f"Proofs.{proof.module if proof is P256_MOD_POW or isinstance(proof, (P256FieldProof, P256ProjectiveProof)) else leaf}"
    def replay_module(isa):
        if isinstance(proof, P256ProjectiveProof):
            if proof is P256_POINT_AFFINE and isa == "ARM":
                return f"Proofs.{leaf}.ARMFPCR"
            return f"Proofs.{leaf}.{isa}Equal"
        return f"{module}.{isa}Equal" if proof in (SECP256K1_SIGN, SECP256K1_VERIFY, P256_SIGN, P256_VERIFY) else module
    replay = subprocess.check_output([sys.executable, "-I", suite / "replay_audited_proofs.py", module,
                                      audit.resolve(), "--isa-module", "ARM64", replay_module("ARM"), "--isa-module",
                                      "RISCV64", replay_module("RISCV"), "--isa-module", "X86_64", replay_module("X86"),
                                      "--lean-thread-stack-kb", "400000"], cwd=root)
    if replay != (output / f"{proof.name}-kernel.log").read_bytes():
        raise ValueError("fresh secp256k1 modular arithmetic kernel replay differs")
    if proof in (SECP256K1_SIGN, SECP256K1_VERIFY, P256_SIGN, P256_VERIFY):
        actual = subprocess.check_output([sys.executable, "-I", suite / f"test_{curve}_sign_callers.py",
                                          build.resolve(), "--operation", op.lower()], cwd=root)
        if actual != (output / f"{proof.name}-mutations.log").read_bytes():
            raise ValueError(f"{proof.name} fresh call mutation results differ")
    elif proof is P256_MOD_POW:
        mutations = subprocess.check_output([sys.executable, "-I", suite / "test_secp256k1_mod_pow_callers.py",
                                              build.resolve(), "p256"], cwd=root)
        if mutations != (output / "p256-mod-pow-mutations.log").read_bytes():
            raise ValueError("fresh P-256 exponentiation caller mutation results differ")
    elif not isinstance(proof, (P256FieldProof, P256ProjectiveProof)):
        subprocess.run([sys.executable, "-I", suite / f"test_{proof.name.replace('-', '_')}_callers.py", build.resolve()],
                       cwd=root, check=True)


def check_fp2_compat_logs(output, proof, audit):
    bridges = [line for line in audit if line.startswith("ETHLIB PASS ")]
    if len(bridges) != 1 or not bridges[0].startswith(f"ETHLIB PASS {proof.ethlib_adapter}: "):
        raise ValueError(f"{proof.name} missing EthLib adapter audit")
    for line in audit:
        if "AXIOMS PASS " in line or "ETHLIB PASS " in line:
            match = re.fullmatch(r"(?:AXIOMS|ETHLIB) PASS [\w.]+: \[(.*)\]", line)
            if not match or set(match[1].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"{proof.name} invalid axiom list")
    sail = [line.removeprefix("SAIL CLAIM PASS ") for line in audit if line.startswith("SAIL CLAIM PASS ")]
    if sail != [name for name in proof.theorems if ".RISCV64." in name]:
        raise ValueError(f"{proof.name} missing Sail audit")
    if (output / f"{proof.name}-statement.log").read_bytes():
        raise ValueError(f"{proof.name} unexpected statement diagnostics")
    for isa in ("ARM", "X86", "RISCV"):
        replay = (output / f"{proof.name}-{isa}-kernel.log").read_text()
        if replay != f"leanchecker --fresh Proofs.{proof.namespace}.{isa}Equal passed\n":
            raise ValueError(f"{proof.name} missing clean {isa} replay")
    if isinstance(proof, Fp2LegacyNegProof):
        replay = (output / f"{proof.name}-EthLib-kernel.log").read_text()
        if replay != "leanchecker --fresh Proofs.BlsFp2NegLegacy.EthLibAdapter passed\n":
            raise ValueError(f"{proof.name} missing EthLib adapter replay")
    count = {"BlsFp2MulNrCompat": 12, "BlsFp2NegLegacy": 10}.get(proof.namespace, 15)
    profiles = ("linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64")
    direct = (output / f"{proof.name}-direct.log").read_text().splitlines()
    if direct != [f"{target}: {count} {proof.functions[0]} ABI vectors passed" for target in profiles]:
        raise ValueError(f"{proof.name} incomplete direct vector evidence")


def evidence(root, build, output, proof=HMAC):
    secp_checks = {}
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        secp_checks = secp_modular_logs(output, proof) or {}
    audit = re.sub(r",\n\s+", ", ", (output / f"{proof.name}-axioms.log").read_text()).splitlines()
    if isinstance(proof, Fp2CompatProof):
        check_fp2_compat_logs(output, proof, audit)
    if isinstance(proof, KzgBatchProof):
        from kzg_batch_evidence import check_logs
        proof.check_scope(root)
        check_logs(output, proof, audit)
    passed = [line.split("AXIOMS PASS ", 1)[1].split(":", 1)[0] for line in audit if "AXIOMS PASS " in line]
    if proof.name == "ed25519-sign":
        from ed25519_sign_evidence import BRIDGE
        passed = [name for name in passed if name not in BRIDGE]
    if proof.name == "ed25519-verify":
        from ed25519_verify_evidence import SUPPORTING
        passed = [name for name in passed if name not in SUPPORTING]
    if len(passed) != len(proof.theorems) or set(passed) != proof.theorems:
        raise ValueError(f"{proof.name} axiom audit differs from the registered theorems")
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "bls-fp2-mul-fp", "sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-add", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        approved = {"propext", "Quot.sound", "Classical.choice"}
        for line in audit:
            if "AXIOMS PASS " in line:
                match = re.fullmatch(r"AXIOMS PASS [\w.]+: \[(.*)\]", line)
                if match is None or set(match[1].split(", ")) != approved:
                    raise ValueError(f"{proof.name} axiom audit lists an unapproved set")
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "kzg-shift-vals", "bls-fp2-mul-fp", "sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-add", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "keccak-256", "bls-fp2-sgn0", "ed25519-point-encode", "ed25519-point-double", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "p256-public-key", "bls-fp6-neg", "bls-g1-mul", "bls-g1-add", "bls-g1-in-subgroup", "bls-g1-decode", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "bls-g1-uncompress", "bls-fp-mul-standard", "bls-fp-add-standard", "bls-fp-sub-standard", "bls-fp-inverse", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "bls-g1-compress", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        kernel_log = (output / f"{proof.name}-kernel.log").read_text()
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel_log, re.MULTILINE)
        if len(replayed) != len(proof.theorems) or set(replayed) != proof.theorems:
            raise ValueError(f"{proof.name} fresh kernel replay differs")
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify", "p256-ecdh", "p256-point-load", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "kzg-shift-vals", "sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-mul", "ed25519-point-decode"}:
        lines = kernel_log.splitlines()
        header = "Replaying 1 audited declarations and their dependencies in a fresh kernel"
        if lines[::2] != [header] * len(proof.theorems) or lines[1::2] != [f"KERNEL PASS {name}" for name in replayed]:
            raise ValueError(f"{proof.name} fresh kernel replay must contain one run for each ISA")
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "kzg-shift-vals", "bls-fp2-mul-fp", "sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-add", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "keccak-256", "bls-fp2-sgn0", "ed25519-point-encode", "ed25519-point-double", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "bls-fp6-neg", "bls-fp-mul-standard", "bls-fp-add-standard", "bls-fp-sub-standard", "bls-g1-in-subgroup", "bls-g1-decode", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "bls-g1-uncompress", "bls-fp-inverse", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "bls-g1-compress", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        sail = [line.removeprefix("SAIL CLAIM PASS ") for line in audit if line.startswith("SAIL CLAIM PASS ")]
        rv64 = {name for name in proof.theorems if "RISCV64" in name.split(".")}
        if len(sail) != 1 or set(sail) != rv64:
            raise ValueError(f"{proof.name} Sail claim audit differs")
    if proof.name in {"kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly"}:
        stem = proof.namespace
        frames = [line.removeprefix("FPCR FRAME PASS ").split(":", 1)[0]
                  for line in audit if line.startswith("FPCR FRAME PASS ")]
        expected = [f"Crypto.{stem}.ARM64.FramedSchedule.preservesFPCR",
                    f"Crypto.{stem}.ARM64.referenceWithFPCR"]
        if proof.name == "kzg-fr-inverse":
            expected = ["Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
                        "Crypto.Kzg.FrInverse.Qualified.ARM64.referenceWithFPCR"]
        if proof.name == "kzg-roots-of-unity":
            expected = ["Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
                        "Crypto.Kzg.RootsOfUnity.Qualified.ARM64.reference_with_fpcr"]
        if proof.name == "kzg-blob-to-poly":
            expected = ["Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR",
                        "Crypto.Kzg.BlobToPoly.ARM64.preserves_fpcr"]
        if sorted(frames) != sorted(expected):
            raise ValueError(f"{proof.name} requires both ARM64 FPCR frame audits")
    if proof.name == "ed25519-point-mul":
        prefix = "FPCR FRAME PASS "
        checked = [line[len(prefix):].split(":", 1)[0] for line in audit if line.startswith(prefix)]
        if sorted(checked) != ["Crypto.Ed25519.PointMul.ARM64.FramedSchedule.preservesFPCR",
                               "Crypto.Ed25519.PointMul.ARM64.resultWithFPCR"]:
            raise ValueError("Ed25519 point multiplication requires both ARM64 FPCR frame audits")
    if proof.name == "x25519":
        expected_vectors = [
            "vectors/x25519-rfc.bin: 1006 X25519 reference vectors passed (1006 success, 0 zero with unchanged output)",
            "vectors/x25519-wycheproof.bin: 518 X25519 reference vectors passed (487 success, 31 zero with unchanged output)",
            "vectors/x25519-generated.bin: 855 X25519 reference vectors passed (849 success, 6 zero with unchanged output)",
        ]
        if (output / "x25519-reference-vectors.log").read_text().splitlines() != expected_vectors:
            raise ValueError("x25519 pinned EthLib reference vector checks differ")
    bridge = secp_checks
    if proof.name == "keccak-256":
        bridge = keccak_claim_audits()
        fpcr = [line for line in audit if line.startswith("FPCR CLAIM PASS ")]
        if fpcr != ["FPCR CLAIM PASS " + bridge["arm64_fpcr_audit"]]:
            raise ValueError("Keccak-256 requires a positive arbitrary-FPCR schedule audit")
        approved = {"propext", "Quot.sound", "Classical.choice"}
        for line in audit:
            if "AXIOMS PASS " in line:
                match = re.fullmatch(r"AXIOMS PASS [\w.]+: \[(.*)\]", line)
                if match is None or (set(match[1].split(", ")) if match[1] else set()) - approved:
                    raise ValueError("Keccak-256 axiom audit lists an unapproved axiom")
    if proof.name == "kzg-bit-reversal":
        prefix = "kzg-bit-reversal-"
        fpcr = "FPCR CLAIM PASS Crypto.KzgBitReversal.ARM64.kzg_bit_reversal.equal"
        if [line for line in audit if line.startswith("FPCR CLAIM PASS ")] != [fpcr]:
            raise ValueError("KZG bit reversal requires an arbitrary-FPCR frame audit")
        for suffix in ("typed", "vectors"):
            if (output / f"{prefix}{suffix}.log").read_bytes():
                raise ValueError(f"KZG bit reversal {suffix} validation log differs")
        axiom_log = (output / f"{prefix}bridge-axioms.log").read_text()
        audited = re.findall(r"^AXIOMS PASS ([\w.]+): \[(.*)\]$", axiom_log, re.MULTILINE)
        approved = {"propext", "Quot.sound", "Classical.choice"}
        if sorted(name for name, _ in audited) != list(KZG_BIT_REVERSAL_BRIDGE) or any(
                set(axioms.split(", ")) - approved for _, axioms in audited):
            raise ValueError("KZG bit reversal EthLib bridge axiom audit differs")
        kernel = (output / f"{prefix}bridge-kernel.log").read_text().splitlines()
        if kernel != ["Replaying 2 audited declarations and their dependencies in a fresh kernel",
                      *(f"KERNEL PASS {name}" for name in KZG_BIT_REVERSAL_BRIDGE)]:
            raise ValueError("KZG bit reversal EthLib fresh kernel replay differs")
        native = (output / f"{prefix}native.log").read_text().splitlines()
        profiles = tuple(line for line in native if line.startswith("linux-"))
        if profiles != KZG_BIT_REVERSAL_NATIVE:
            raise ValueError("KZG bit reversal native profiles differ")
        offsets = [native.index(profile) for profile in profiles] + [len(native)]
        for start, stop in zip(offsets, offsets[1:]):
            required = {
                "PASS 55 direct KZG bit-reversal vectors, guards, and ABI",
                "PASS kzg-generated.bin: 9 cases",
                "PASS kzg-official.bin: 303 cases",
                "PASS abi crypto_kzg_recover_cells_and_kzg_proofs: kept registers, stack pointer and flags",
            }
            if not required <= set(native[start:stop]):
                raise ValueError(f"KZG bit reversal native ABI or production vectors differ for {native[start]}")
        bridge = kzg_bit_reversal_bridge_checks()
    if proof.name == "ed25519-sign":
        from ed25519_sign_evidence import check_audit, check_native
        check_audit(output, replay=True)
        check_native(output)
        bridge = ed25519_sign_bridge_checks(root)
    if proof.name == "ed25519-verify":
        from ed25519_verify_evidence import bridge_checks, check_audit, check_native
        check_audit(output, replay=True)
        check_native(output)
        bridge = bridge_checks(root)
    if proof.name == "ed25519-hash":
        from ed25519_hash_evidence import native_checks, validate_audits
        validate_audits(output, proof.theorems, replay=True)
        native_checks(output)
        bridge = ed25519_hash_bridge_checks(root)
    if proof.name == "kzg-domain":
        prefix = "kzg-domain-"
        frame = [line.split("FPCR FRAME PASS ", 1)[1].split(":", 1)[0]
                 for line in audit if "FPCR FRAME PASS " in line]
        if frame != [KZG_DOMAIN_FPCR]:
            raise ValueError("KZG domain requires the arbitrary-FPCR frame audit")
        if (output / f"{prefix}fpcr-kernel.log").read_text().splitlines() != [
                "Replaying 1 audited declarations and their dependencies in a fresh kernel",
                f"KERNEL PASS {KZG_DOMAIN_FPCR}"]:
            raise ValueError("KZG domain fresh FPCR frame kernel replay differs")
        if (output / f"{prefix}typed.log").read_bytes():
            raise ValueError("KZG domain typed validation log differs")
        if (output / f"{prefix}vectors.log").read_text().splitlines() != [
                f"{KZG_DOMAIN_VECTORS}  kzg-domain-montgomery.bin"]:
            raise ValueError("KZG domain pinned Montgomery table differs")
        if sha256((output / f"{prefix}montgomery.bin").read_bytes()) != KZG_DOMAIN_VECTORS:
            raise ValueError("KZG domain emitted Montgomery table differs")
        axiom_log = (output / f"{prefix}bridge-axioms.log").read_text()
        audited = re.findall(r"AXIOMS PASS ([\w.]+): \[(.*)\]", axiom_log)
        approved = {"propext", "Quot.sound", "Classical.choice"}
        if sorted(name for name, _ in audited) != list(KZG_DOMAIN_BRIDGE) or any(
                set(axioms.split(", ")) - approved for _, axioms in audited):
            raise ValueError("KZG domain EthLib bridge axiom audit differs")
        if (output / f"{prefix}bridge-kernel.log").read_text().splitlines() != [
                "Replaying 2 audited declarations and their dependencies in a fresh kernel",
                *(f"KERNEL PASS {name}" for name in KZG_DOMAIN_BRIDGE)]:
            raise ValueError("KZG domain EthLib fresh kernel replay differs")
        native = (output / f"{prefix}native.log").read_text().splitlines()
        profiles = tuple(line for line in native if line.startswith("linux-"))
        if profiles != KZG_DOMAIN_NATIVE:
            raise ValueError("KZG domain native profiles differ")
        offsets = [native.index(profile) for profile in profiles] + [len(native)]
        for start, stop in zip(offsets, offsets[1:]):
            required = {
                "PASS all 4096 domain entries with both output fills, guards, and ABI",
                "PASS kzg-generated.bin: 9 cases",
                "PASS kzg-official.bin: 303 cases",
                "PASS abi crypto_kzg_recover_cells_and_kzg_proofs: kept registers, stack pointer and flags",
            }
            if not required <= set(native[start:stop]):
                raise ValueError(f"KZG domain ABI or production vectors differ for {native[start]}")
        if tuple((output / f"{prefix}mutations.log").read_text().splitlines()) != KZG_DOMAIN_MUTATIONS:
            raise ValueError("KZG domain linked mutation evidence differs")
        bridge = kzg_domain_bridge_checks()
    if proof.name == "ed25519-public-key":
        from ed25519_public_key_evidence import native_checks, validate_audits
        validate_audits(output, proof.theorems, replay=True)
        native_checks(output)
        bridge = ed25519_public_key_bridge_checks(root)
    if proof.name == "ed25519-point-decode":
        from ed25519_point_decode_evidence import native_checks, validate_audits
        validate_audits("\n".join(audit), proof.theorems, kernel_log)
        bridge = native_checks(build)
    if proof.name == "sha512-update":
        fpcr = "FPCR CLAIM PASS Crypto.SHA512Update.ARM64.sha512_update.equal"
        if [line for line in audit if line.startswith("FPCR CLAIM PASS ")] != [fpcr]:
            raise ValueError("SHA-512 update requires a positive arbitrary-FPCR frame audit")
        if (output / "sha512-update-typed.log").read_bytes():
            raise ValueError("SHA-512 update typed statement log differs")
        if (output / "sha512-update-reference-vectors.log").read_text().splitlines() != [
                "PASS 10899 SHA-512 streaming reference cases"]:
            raise ValueError("SHA-512 update reference vector checks differ")
        direct = []
        production = (output / "sha512-update-production.log").read_text().splitlines()
        profiles = [
            ("linux-x86_64", 768), ("linux-x86_64-sha", 768), ("linux-arm64", 752),
            ("linux-arm64-sha", 752), ("linux-riscv64", 864),
        ]
        for profile, stack in profiles:
            direct.extend([profile, f"PASS 10899 SHA-512 update cases, ABI and stack {stack} <= {stack} bytes"])
        if (output / "sha512-update-native.log").read_text().splitlines() != direct:
            raise ValueError("SHA-512 update direct ABI vectors differ")
        indices = [production.index(profile) for profile, _ in profiles] + [len(production)]
        if indices != sorted(indices) or len(set(indices)) != len(indices):
            raise ValueError("SHA-512 update production profiles differ")
        for index, (_, stack) in enumerate(profiles):
            lines = production[indices[index]+1:indices[index+1]]
            required = {"PASS sha512-cavp.bin: 257 cases", "PASS sha512-generated.bin: 331 cases",
                        f"PASS stack crypto_sha512_update: {stack} bytes, cap 4096",
                        "PASS abi crypto_sha512_update: kept registers, stack pointer and flags"}
            if not required <= set(lines):
                raise ValueError("SHA-512 update production vectors, stack or ABI checks differ")
        bridge = sha512_update_bridge_checks()
        name = bridge["ethlib_axiom_audit"][0]
        axiom_log = (output / "sha512-update-ethlib-axioms.log").read_text()
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+): \[(.*)\]$", axiom_log, re.MULTILINE)
        kernel = (output / "sha512-update-ethlib-kernel.log").read_text().splitlines()
        if (len(audited) != 1 or audited[0][0] != name or
                set(audited[0][1].split(", ")) - {"", "propext", "Quot.sound", "Classical.choice"} or
                kernel != ["Replaying 1 audited declarations and their dependencies in a fresh kernel",
                           f"KERNEL PASS {name}"]):
            raise ValueError("SHA-512 update EthLib bridge or fresh kernel replay differs")
    if proof.name == "ed25519-expand":
        validate_expand_audits(output, replay=True)
        bridge = expand_bridge_checks(root)
        profiles = ["linux-x86_64", "linux-x86_64-sha", "linux-arm64", "linux-arm64-sha", "linux-riscv64"]
        native = (output / "ed25519-expand-native.log").read_text().splitlines()
        expected = [
            line
            for profile, used, cap in zip(profiles, [1168, 1168, 1200, 1200, 1360], [1168, 1168, 1216, 1216, 1360])
            for line in (profile, f"PASS 1285 seeds with two output patterns, peak stack {used}/{cap} bytes")
        ]
        if native != expected:
            raise ValueError("Ed25519 Expand direct native checks differ")
        production = (output / "ed25519-expand-production.log").read_text().splitlines()
        positions = [production.index(profile) for profile in profiles] + [len(production)]
        if positions != sorted(positions):
            raise ValueError("Ed25519 Expand production profiles differ")
        for start, end in zip(positions, positions[1:]):
            lines = production[start:end]
            for vectors, count in [("rfc8032", 15), ("wycheproof", 195), ("generated", 1429)]:
                if f"PASS ed25519-{vectors}.bin: {count} cases" not in lines:
                    raise ValueError("Ed25519 Expand production vector checks differ")
            for symbol in ("public_key", "sign", "verify"):
                if not all(any(line.startswith(f"PASS {kind} crypto_ed25519_{symbol}:") for line in lines)
                           for kind in ("abi", "stack")):
                    raise ValueError("Ed25519 Expand production ABI checks differ")
    if proof.name == "sha512-one-shot":
        bridge = sha512_one_shot_bridge_checks()
        fpcr = "FPCR CLAIM PASS " + bridge["arm64_fpcr_audit"]
        if [line for line in audit if line.startswith("FPCR CLAIM PASS ")] != [fpcr]:
            raise ValueError("SHA-512 one-shot requires an arbitrary-FPCR frame audit")
        if (output / "sha512-one-shot-typed.log").read_bytes():
            raise ValueError("SHA-512 one-shot typed statement log differs")
        if (output / "sha512-one-shot-reference-vectors.log").read_text().splitlines() != [
                "vectors/sha512-cavp.bin: 257 SHA-512 vectors passed",
                "vectors/sha512-generated.bin: 331 SHA-512 vectors passed"]:
            raise ValueError("SHA-512 one-shot reference checks differ")
        profiles = [("linux-x86_64", 1040), ("linux-x86_64-sha", 1040), ("linux-arm64", 1056),
                    ("linux-arm64-sha", 1056), ("linux-riscv64", 1184)]
        direct = []
        production = (output / "sha512-one-shot-production.log").read_text().splitlines()
        indices = [production.index(profile) for profile, _ in profiles] + [len(production)]
        if indices != sorted(indices) or len(set(indices)) != len(indices):
            raise ValueError("SHA-512 one-shot production profile order differs")
        for index, (profile, stack) in enumerate(profiles):
            direct.extend([profile, f"PASS 6150 one-shot SHA-512 ABI, guard and digest cases within {stack} stack bytes"])
            lines = production[indices[index]+1:indices[index+1]]
            required = {"PASS sha512-cavp.bin: 257 cases", "PASS sha512-generated.bin: 331 cases",
                        f"PASS stack crypto_sha512: {stack} bytes, cap 4096",
                        "PASS abi crypto_sha512: kept registers, stack pointer and flags"}
            if not required <= set(lines):
                raise ValueError("SHA-512 one-shot production vectors, stack or ABI checks differ")
        if (output / "sha512-one-shot-native.log").read_text().splitlines() != direct:
            raise ValueError("SHA-512 one-shot direct ABI vectors differ")
        name = bridge["ethlib_axiom_audit"][0]
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+): \[(.*)\]$",
                             (output / "sha512-one-shot-ethlib-axioms.log").read_text(), re.MULTILINE)
        kernel = (output / "sha512-one-shot-ethlib-kernel.log").read_text().splitlines()
        if (len(audited) != 1 or audited[0][0] != name or
                set(audited[0][1].split(", ")) - {"", "propext", "Quot.sound", "Classical.choice"} or
                kernel != ["Replaying 1 audited declarations and their dependencies in a fresh kernel",
                           f"KERNEL PASS {name}"]):
            raise ValueError("SHA-512 one-shot EthLib bridge or fresh kernel replay differs")
    if proof.name == "sha512-final":
        bridge = sha512_final_bridge_checks()
        names = set(bridge["ethlib_axiom_audit"])
        axiom_log = (output / "sha512-final-ethlib-axioms.log").read_text()
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+): \[(.*)\]$", axiom_log, re.MULTILINE)
        kernel = (output / "sha512-final-ethlib-kernel.log").read_text().splitlines()
        if (len(audited) != len(names) or {name for name, _ in audited} != names or
                any(set(axioms.split(", ")) - {"", "propext", "Quot.sound", "Classical.choice"}
                    for _, axioms in audited) or
                kernel[:1] != ["Replaying 3 audited declarations and their dependencies in a fresh kernel"] or
                len(kernel[1:]) != len(names) or set(kernel[1:]) != {f"KERNEL PASS {name}" for name in names}):
            raise ValueError("SHA-512 Final EthLib bridge or fresh kernel replay differs")
    if proof.name == "ed25519-fe-mul":
        bridge_names = set(ed25519_fe_mul_bridge_checks()["rfc8032_field_axiom_audit"])
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-fe-mul-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-mul-rfc-kernel.log").read_text(), re.MULTILINE)
        roots = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-mul-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or len(replayed) != len(bridge_names) or set(replayed) != bridge_names or len(roots) != len(proof.theorems) or set(roots) != proof.theorems:
            raise ValueError("Ed25519 field multiplication RFC bridge or kernel replay differs")
        bridge = ed25519_fe_mul_bridge_checks()
    if proof.name == "ed25519-fe-add":
        bridge_names = set(ed25519_add_bridge_checks()["rfc8032_field_axiom_audit"])
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-fe-add-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-add-rfc-kernel.log").read_text(), re.MULTILINE)
        roots = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-add-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or len(replayed) != len(bridge_names) or set(replayed) != bridge_names or len(roots) != len(proof.theorems) or set(roots) != proof.theorems:
            raise ValueError("Ed25519 field addition RFC bridge or kernel replay differs")
        bridge = ed25519_add_bridge_checks()
    if proof.name == "ed25519-fe-sub":
        bridge_names = set(ed25519_sub_bridge_checks()["rfc8032_field_axiom_audit"])
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-fe-sub-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-sub-rfc-kernel.log").read_text(), re.MULTILINE)
        roots = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-sub-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or len(replayed) != len(bridge_names) or set(replayed) != bridge_names or len(roots) != len(proof.theorems) or set(roots) != proof.theorems:
            raise ValueError("Ed25519 field subtraction RFC bridge or kernel replay differs")
        bridge = ed25519_sub_bridge_checks()
    if proof.name == "ed25519-fe-freeze":
        bridge_names = set(ed25519_freeze_bridge_checks()["rfc8032_field_axiom_audit"])
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-fe-freeze-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-freeze-rfc-kernel.log").read_text(), re.MULTILINE)
        roots = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-fe-freeze-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or len(replayed) != len(bridge_names) or set(replayed) != bridge_names or len(roots) != len(proof.theorems) or set(roots) != proof.theorems:
            raise ValueError("Ed25519 field freeze RFC bridge or kernel replay differs")
        bridge = ed25519_freeze_bridge_checks()
    if proof.name == "ed25519-scalar-mul":
        bridge_names = {"Crypto.Ed25519.ScalarMul.generic_at_order", "Crypto.Ed25519.ScalarMul.rfcMontgomery_value", "Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced", "Crypto.Ed25519.ScalarAdd.caller_record_is_order"}
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-scalar-mul-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-scalar-mul-rfc-kernel.log").read_text(), re.MULTILINE)
        roots = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-scalar-mul-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or len(replayed) != len(bridge_names) or set(replayed) != bridge_names or len(roots) != len(proof.theorems) or set(roots) != proof.theorems:
            raise ValueError("Ed25519 scalar multiplication RFC bridge or kernel replay differs")
        bridge = ed25519_scalar_mul_bridge_checks()
    if proof.name == "ed25519-scalar-reduce":
        bridge_names = {"Crypto.Ed25519.ScalarReduce.order_eq_rfc", "Crypto.Ed25519.ScalarReduce.reference_eq_rfc"}
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-scalar-reduce-rfc-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-scalar-reduce-rfc-kernel.log").read_text(), re.MULTILINE)
        root_replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "ed25519-scalar-reduce-kernel.log").read_text(), re.MULTILINE)
        if (len(audited) != len(bridge_names) or set(audited) != bridge_names or
                len(replayed) != len(bridge_names) or set(replayed) != bridge_names or
                len(root_replayed) != len(proof.theorems) or set(root_replayed) != proof.theorems):
            raise ValueError("Ed25519 scalar reduction RFC bridge or fresh kernel replay differs")
        bridge = ed25519_scalar_reduce_bridge_checks()
    if proof.name == "ed25519-scalar-add":
        bridge_names = {"Crypto.Ed25519.ScalarAdd.generic_at_order", "Crypto.Ed25519.ScalarAdd.caller_record_is_order"}
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", (output / "ed25519-scalar-add-reference-axioms.log").read_text())
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", (output / "modular-add-kernel.log").read_text(), re.MULTILINE)
        if len(audited) != len(bridge_names) or set(audited) != bridge_names or not (proof.theorems | bridge_names) <= set(replayed):
            raise ValueError("Ed25519 scalar add RFC specialization or fresh kernel replay differs")
        bridge = ed25519_scalar_add_bridge_checks()
    if proof.name == "bls-g1-neg":
        bridges = BLS_G1_NEG_BRIDGE
        axiom_log = (output / "bls-g1-neg-bridge-axioms.log").read_text()
        kernel_log = (output / "bls-g1-neg-kernel.log").read_text()
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", axiom_log)
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel_log, re.MULTILINE)
        if len(audited) != len(bridges) or set(audited) != bridges or len(replayed) != len(bridges | proof.theorems) or set(replayed) != bridges | proof.theorems:
            raise ValueError("BLS G1 neg EthLib bridge audit or fresh kernel replay differs")
        bridge = bls_g1_neg_bridge_checks()
    if proof.name == "p256-point-add":
        bridge = {**bridge, **point_add_bridge_evidence(output)}
    if proof.name == "p256-point-mul":
        bridge = {**bridge, **point_mul_bridge_evidence(output)}
    if proof.name == "p256-public-key":
        axiom_log = (output / "p256-public-key-bridge-axioms.log").read_text()
        kernel_log = (output / "p256-public-key-bridge-kernel.log").read_text()
        audited = re.findall(r"\bAXIOMS PASS ([\w.]+):", axiom_log)
        replayed = re.findall(r"^KERNEL PASS ([\w.]+)$", kernel_log, re.MULTILINE)
        if len(audited) != len(P256_PUBLIC_KEY_BRIDGE) or set(audited) != P256_PUBLIC_KEY_BRIDGE:
            raise ValueError("p256-public-key EthLib bridge axiom audit differs")
        if len(replayed) != len(P256_PUBLIC_KEY_BRIDGE) or set(replayed) != P256_PUBLIC_KEY_BRIDGE:
            raise ValueError("p256-public-key EthLib bridge kernel replay differs")
        bridge = {**bridge, **public_key_bridge_checks()}
    artifacts = (proof.check_artifacts or check_artifacts)(build, "llvm-nm", root)
    if isinstance(proof, (Fp2CompatProof, KzgBatchProof)):
        artifacts = json.loads(raw_json(artifacts))
        if json.loads((output / f"{proof.name}-artifacts.json").read_text()) != artifacts:
            raise ValueError(f"{proof.name} linked artifact evidence differs")
    if proof in (SECP256K1_SIGN, SECP256K1_VERIFY, P256_SIGN, P256_VERIFY) and json.loads((output / f"{proof.name}-artifacts.json").read_text()) != artifacts:
        raise ValueError("ECDSA artifacts differ from the linked build")
    if proof.name in {"kzg-fr-inverse", "kzg-roots-of-unity", "kzg-challenge", "kzg-cell-challenge"}:
        artifacts = json.loads(raw_json(artifacts))
    if proof.name in {"kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge"} and json.loads(
            (output / f"{proof.name}-artifacts.json").read_text()) != artifacts:
        raise ValueError(f"{proof.name} artifact evidence differs from the linked build")
    if proof.name in {"kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly"}:
        if json.loads((output / f"{proof.name}-artifacts.json").read_text()) != artifacts:
            raise ValueError("Fr byte-codec artifact evidence differs from the linked build")
        for suffix in ("typed", "vectors"):
            if (output / f"{proof.name}-{suffix}.log").read_bytes():
                raise ValueError(f"Fr byte-codec {suffix} validation log differs")
    if proof.name in {"kzg-challenge", "kzg-cell-challenge"}:
        for suffix in ("typed", "vectors"):
            if (output / f"{proof.name}-{suffix}.log").read_bytes():
                raise ValueError(f"KZG challenge {suffix} check was not clean")
    if proof.name == "kzg-blob-to-poly":
        bridge = blob_to_poly_test_evidence(output)
    if proof.name == "bls-fp6-mul-v":
        if json.loads((output / "bls-fp6-mul-v-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS Fp6 multiplication by v artifacts differ from the linked build")
        bridge = bls_fp6_mul_v_test_evidence(output)
    if proof.name == "kzg-shift-vals":
        bridge = kzg_shift_vals_test_evidence(root, build, output, artifacts)
    if proof.name == "poly1305-emit":
        from poly1305_emit_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "poly1305":
        from poly1305_mac_evidence import test_evidence
        bridge = test_evidence(output, artifacts)

    if proof.name == "chacha20-aead-encrypt":
        from chacha20_aead_encrypt_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "chacha20-aead-decrypt":
        from chacha20_aead_decrypt_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "chacha20-xor":
        from chacha20_xor_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "chacha20-block":
        from chacha20_block_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "poly1305-blocks":
        from poly1305_blocks_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "poly1305-init":
        from poly1305_init_evidence import test_evidence
        bridge = test_evidence(output, artifacts)
    if proof.name == "bls-fp2-mul":
        if json.loads((output / "bls-fp2-mul-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS Fp2 multiplication artifacts differ from the linked build")
        bridge = bls_fp2_mul_test_evidence(output)
    if proof.name == "bls-fp2-square":
        if json.loads((output / "bls-fp2-square-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS Fp2 squaring artifacts differ from the linked build")
        bridge = bls_fp2_square_test_evidence(output)
    if proof.name == "bls-g1-affine":
        if json.loads((output / "bls-g1-affine-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("G1 affine artifacts differ from the linked build")
        bridge = bls_g1_affine_test_evidence(output)
    if proof.name == "bls-g2-affine":
        if json.loads((output / "bls-g2-affine-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("G2 affine artifacts differ from the linked build")
        bridge = bls_g2_affine_test_evidence(output)
    if proof.name == "bls-g2-compress":
        if json.loads((output / "bls-g2-compress-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("G2 compression artifacts differ from the linked build")
        bridge = bls_g2_compress_test_evidence(output)
    if proof.name == "bls-psi2":
        if json.loads((output / "bls-psi2-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("G2 psi2 artifacts differ from the linked build")
        bridge = bls_psi2_test_evidence(output)
    if proof.name == "bls-psi":
        if json.loads((output / "bls-psi-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("G2 psi artifacts differ from the linked build")
        bridge = bls_psi_test_evidence(output)
    if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
        if json.loads((output / f"{proof.name}-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError(f"{proof.name} artifacts differ from the linked build")
        bridge = bls_g2_group_test_evidence(output, proof)
    if proof.name == "bls-fp2-inverse":
        if json.loads((output / "bls-fp2-inverse-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS Fp2 inversion artifacts differ from the linked build")
        bridge = profile_test_evidence(output, proof.name, bls_fp2_inverse_checks())
    if proof.name == "p256-ecdh":
        if json.loads((output / "p256-ecdh-artifacts.json").read_text()) != artifacts:
            raise ValueError("P-256 ECDH artifacts differ from the linked build")
        if hashlib.sha256((output / "p256-ecdh-inputs.txt").read_bytes()).hexdigest() != P256_ECDH_VECTOR_DIGEST:
            raise ValueError("EthLib ECDH vector digest differs")
        from p256_key_evidence import validate as validate_key
        bridge = profile_test_evidence(output, proof.name, p256_ecdh_checks(), direct_count=380)
        bridge.update(validate_key(output, proof))
    if proof.name == "p256-point-load":
        if json.loads((output / "p256-point-load-artifacts.json").read_text()) != artifacts:
            raise ValueError("P-256 point load artifacts differ from the linked build")
        if hashlib.sha256((output / "p256-point-load-inputs.txt").read_bytes()).hexdigest() != P256_POINT_LOAD_VECTOR_DIGEST:
            raise ValueError("EthLib SEC 1 vector digest differs")
        bridge = profile_test_evidence(output, proof.name, p256_point_load_checks(), direct_count=369)
    if proof.name == "bls-fp2-sqrt":
        if json.loads((output / "bls-fp2-sqrt-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS Fp2 square root artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp2-sqrt-inputs.txt").read_bytes()).hexdigest() != BLS_FP2_SQRT_VECTOR_DIGEST:
            raise ValueError("EthLib square root vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp2_sqrt_checks())
    if proof.name == "bls-g1-add-affine":
        if json.loads((output / "bls-g1-add-affine-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS G1 affine addition artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-g1-add-affine-inputs.txt").read_bytes()).hexdigest() != BLS_G1_ADD_AFFINE_VECTOR_DIGEST:
            raise ValueError("EthLib mixed-addition vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_g1_add_affine_checks(), direct_count=128)
    if proof.name == "bls-fp6-inverse":
        if json.loads((output / "bls-fp6-inverse-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-six field inversion artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp6-inverse-inputs.txt").read_bytes()).hexdigest() != BLS_FP6_INVERSE_VECTOR_DIGEST:
            raise ValueError("EthLib Fp6 inversion vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp6_inverse_checks(), direct_count=100)
    if proof.name == "bls-fp12-inverse":
        if json.loads((output / "bls-fp12-inverse-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field inversion artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-inverse-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_INVERSE_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 inversion vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_inverse_checks(), direct_count=100)
    if proof.name == "bls-fp12-mul":
        if json.loads((output / "bls-fp12-mul-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field multiplication artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-mul-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_MUL_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 multiplication vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_mul_checks(), direct_count=100)
    if proof.name == "bls-fp12-cyclotomic-square":
        if json.loads((output / "bls-fp12-cyclotomic-square-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field cyclotomic squaring artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-cyclotomic-square-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_CYCLOTOMIC_SQUARE_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 cyclotomic squaring vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_cyclotomic_square_checks(), direct_count=100)
    if proof.name == "bls-fp12-mul-line":
        if json.loads((output / "bls-fp12-mul-line-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field sparse line multiplication artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-mul-line-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_MUL_LINE_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 sparse line multiplication vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_mul_line_checks(), direct_count=100)
    if proof.name == "bls-final-exponentiation":
        if json.loads((output / "bls-final-exponentiation-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field final exponentiation artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-final-exponentiation-inputs.txt").read_bytes()).hexdigest() != BLS_FINAL_EXPONENTIATION_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 final exponentiation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_final_exponentiation_checks(), direct_count=100)
    if proof.name == "kzg-interpolate":
        if json.loads((output / "kzg-interpolate-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG interpolation artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-interpolate-inputs.bin").read_bytes()).hexdigest() != KZG_INTERPOLATE_VECTOR_DIGEST:
            raise ValueError("EthLib interpolation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_interpolate_checks(), direct_count=144)
    if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
        if json.loads((output / "kzg-compute-verify-cell-kzg-proof-batch-challenge-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG cell batch challenge artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-verify-cell-kzg-proof-batch-challenge-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_VERIFY_CELL_KZG_PROOF_BATCH_CHALLENGE_VECTOR_DIGEST:
            raise ValueError("EthLib cell batch challenge vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_verify_cell_kzg_proof_batch_challenge_checks(), direct_count=320)
    if proof.name == "kzg-compute-challenge":
        if json.loads((output / "kzg-compute-challenge-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG compute challenge artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-challenge-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_CHALLENGE_VECTOR_DIGEST:
            raise ValueError("EthLib compute challenge vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_challenge_checks(), direct_count=448)
    if proof.name == "kzg-compute-blob-kzg-proof":
        if json.loads((output / "kzg-compute-blob-kzg-proof-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG blob proof artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-blob-kzg-proof-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_BLOB_KZG_PROOF_VECTOR_DIGEST:
            raise ValueError("EthLib blob proof vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_blob_kzg_proof_checks(), direct_count=192)
    if proof.name == "kzg-compute-kzg-proof":
        if json.loads((output / "kzg-compute-kzg-proof-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG point proof artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-kzg-proof-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_KZG_PROOF_VECTOR_DIGEST:
            raise ValueError("EthLib point proof vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_kzg_proof_checks(), direct_count=192)
    if proof.name == "kzg-blob-to-kzg-commitment":
        if json.loads((output / "kzg-blob-to-kzg-commitment-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG blob commitment artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-blob-to-kzg-commitment-inputs.bin").read_bytes()).hexdigest() != KZG_BLOB_TO_KZG_COMMITMENT_VECTOR_DIGEST:
            raise ValueError("EthLib blob commitment vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_blob_to_kzg_commitment_checks(), direct_count=112)
    if proof.name == "kzg-compute-cells-and-kzg-proofs":
        if json.loads((output / "kzg-compute-cells-and-kzg-proofs-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG compute cells and KZG proofs artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-cells-and-kzg-proofs-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_CELLS_AND_KZG_PROOFS_VECTOR_DIGEST:
            raise ValueError("EthLib compute cells and KZG proofs vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_cells_and_kzg_proofs_checks(), direct_count=112)
    if proof.name == "kzg-compute-cells":
        if json.loads((output / "kzg-compute-cells-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG compute cells artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-compute-cells-inputs.bin").read_bytes()).hexdigest() != KZG_COMPUTE_CELLS_VECTOR_DIGEST:
            raise ValueError("EthLib compute cells vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_compute_cells_checks(), direct_count=112)
    if proof.name == "kzg-extended-cells":
        if json.loads((output / "kzg-extended-cells-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG extended cells artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-extended-cells-inputs.bin").read_bytes()).hexdigest() != KZG_EXTENDED_CELLS_VECTOR_DIGEST:
            raise ValueError("EthLib extended cells vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_extended_cells_checks(), direct_count=24)
    if proof.name == "kzg-coset-fft":
        if json.loads((output / "kzg-coset-fft-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG coset FFT artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-coset-fft-inputs.bin").read_bytes()).hexdigest() != KZG_COSET_FFT_VECTOR_DIGEST:
            raise ValueError("EthLib coset FFT vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_coset_fft_checks(), direct_count=72)
    if proof.name == "kzg-eval-to-coeff":
        if json.loads((output / "kzg-eval-to-coeff-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG evaluation to coefficients artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-eval-to-coeff-inputs.bin").read_bytes()).hexdigest() != KZG_EVAL_TO_COEFF_VECTOR_DIGEST:
            raise ValueError("EthLib evaluation to coefficients vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_eval_to_coeff_checks(), direct_count=24)
    if proof.name == "kzg-g1-lincomb":
        if json.loads((output / "kzg-g1-lincomb-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG G1 linear combination artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-g1-lincomb-inputs.bin").read_bytes()).hexdigest() != KZG_G1_LINCOMB_VECTOR_DIGEST:
            raise ValueError("EthLib G1 linear combination vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_g1_lincomb_checks(), direct_count=72)
    if proof.name == "kzg-g1-fft":
        if json.loads((output / "kzg-g1-fft-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG G1 FFT artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-g1-fft-inputs.bin").read_bytes()).hexdigest() != KZG_G1_FFT_VECTOR_DIGEST:
            raise ValueError("EthLib G1 FFT vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_g1_fft_checks(), direct_count=20)
    if proof.name == "kzg-fft":
        if json.loads((output / "kzg-fft-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG FFT artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-fft-inputs.bin").read_bytes()).hexdigest() != KZG_FFT_VECTOR_DIGEST:
            raise ValueError("EthLib FFT vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_fft_checks(), direct_count=72)
    if proof.name == "kzg-fk20":
        if json.loads((output / "kzg-fk20-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG FK20 artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-fk20-inputs.bin").read_bytes()).hexdigest() != KZG_FK20_VECTOR_DIGEST:
            raise ValueError("EthLib FK20 vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_fk20_checks(), direct_count=24)
    if proof.name == "kzg-proof-impl":
        if json.loads((output / "kzg-proof-impl-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG proof implementation artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-proof-impl-inputs.bin").read_bytes()).hexdigest() != KZG_PROOF_IMPL_VECTOR_DIGEST:
            raise ValueError("EthLib proof implementation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_proof_impl_checks(), direct_count=24)
    if proof.name == "kzg-evaluate":
        if json.loads((output / "kzg-evaluate-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG evaluation artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-evaluate-inputs.bin").read_bytes()).hexdigest() != KZG_EVALUATE_VECTOR_DIGEST:
            raise ValueError("EthLib evaluation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_evaluate_checks(), direct_count=36)
    if proof.name == "kzg-quotient-in-domain":
        if json.loads((output / "kzg-quotient-in-domain-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG in-domain quotient artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-quotient-in-domain-inputs.bin").read_bytes()).hexdigest() != KZG_QUOTIENT_IN_DOMAIN_VECTOR_DIGEST:
            raise ValueError("EthLib in-domain quotient vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_quotient_in_domain_checks(), direct_count=36)
    if proof.name == "kzg-batch-inverse":
        if json.loads((output / "kzg-batch-inverse-artifacts.json").read_text()) != artifacts:
            raise ValueError("KZG batch inverse artifacts differ from the linked build")
        if hashlib.sha256((output / "kzg-batch-inverse-inputs.bin").read_bytes()).hexdigest() != KZG_BATCH_INVERSE_VECTOR_DIGEST:
            raise ValueError("EthLib batch inverse vector digest differs")
        bridge = profile_test_evidence(output, proof.name, kzg_batch_inverse_checks(), direct_count=108)
    if proof.name == "bls-key-cache-fill":
        if json.loads((output / "bls-key-cache-fill-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS key cache fill artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-key-cache-fill-inputs.bin").read_bytes()).hexdigest() != BLS_KEY_CACHE_FILL_VECTOR_DIGEST:
            raise ValueError("EthLib key cache fill vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_key_cache_fill_checks(), direct_count=120)
        serial = bridge["riscv64_serial_replayed"]
        serial_log = (output / "bls-key-cache-fill-serial-kernel.log").read_text()
        if (re.findall(r"^SERIAL FRAME PASS ([\w.]+):", "\n".join(audit), re.M) != [serial] or
                re.findall(r"^KERNEL PASS ([\w.]+)$", serial_log, re.M) != [serial]):
            raise ValueError("BLS key cache fill serial frame replay differs")
    if proof.name == "bls-eth-aggregate-pubkeys":
        if json.loads((output / "bls-eth-aggregate-pubkeys-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS compressed public key aggregation artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-eth-aggregate-pubkeys-inputs.bin").read_bytes()).hexdigest() != BLS_ETH_AGGREGATE_PUBKEYS_VECTOR_DIGEST:
            raise ValueError("EthLib compressed public key aggregation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_eth_aggregate_pubkeys_checks(), direct_count=64)
        serial = bridge["riscv64_serial_replayed"]
        serial_log = (output / "bls-eth-aggregate-pubkeys-serial-kernel.log").read_text()
        if (re.findall(r"^SERIAL FRAME PASS ([\w.]+):", "\n".join(audit), re.M) != [serial] or
                re.findall(r"^KERNEL PASS ([\w.]+)$", serial_log, re.M) != [serial]):
            raise ValueError("BLS compressed public key aggregation serial frame replay differs")
    if proof.name == "bls-aggregate-keys":
        if json.loads((output / "bls-aggregate-keys-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS public key aggregation artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-aggregate-keys-inputs.bin").read_bytes()).hexdigest() != BLS_AGGREGATE_KEYS_VECTOR_DIGEST:
            raise ValueError("EthLib public key aggregation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_aggregate_keys_checks(), direct_count=64)
        serial = bridge["riscv64_serial_replayed"]
        serial_log = (output / "bls-aggregate-keys-serial-kernel.log").read_text()
        if (re.findall(r"^SERIAL FRAME PASS ([\w.]+):", "\n".join(audit), re.M) != [serial] or
                re.findall(r"^KERNEL PASS ([\w.]+)$", serial_log, re.M) != [serial]):
            raise ValueError("BLS public key aggregation serial frame replay differs")
    if proof.name == "bls-sk-to-pk":
        if json.loads((output / "bls-sk-to-pk-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS public key derivation artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-sk-to-pk-inputs.bin").read_bytes()).hexdigest() != BLS_SK_TO_PK_VECTOR_DIGEST:
            raise ValueError("EthLib public key derivation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_sk_to_pk_checks(), direct_count=38)
    if proof.name == "bls-iso-map-g2":
        if json.loads((output / "bls-iso-map-g2-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS G2 isogeny artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-iso-map-g2-inputs.txt").read_bytes()).hexdigest() != BLS_ISO_MAP_G2_VECTOR_DIGEST:
            raise ValueError("EthLib G2 isogeny vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_iso_map_g2_checks(), direct_count=120)
    if proof.name == "bls-swu-g":
        if json.loads((output / "bls-swu-g-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS SWU polynomial artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-swu-g-inputs.txt").read_bytes()).hexdigest() != BLS_SWU_G_VECTOR_DIGEST:
            raise ValueError("EthLib SWU polynomial vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_swu_g_checks(), direct_count=120)
    if proof.name == "bls-fp12-cyclotomic-pow":
        if json.loads((output / "bls-fp12-cyclotomic-pow-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field cyclotomic exponentiation artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-cyclotomic-pow-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_CYCLOTOMIC_POW_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 cyclotomic exponentiation vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_cyclotomic_pow_checks(), direct_count=120)
    if proof.name == "bls-fp12-frobenius":
        if json.loads((output / "bls-fp12-frobenius-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field Frobenius artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-frobenius-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_FROBENIUS_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 Frobenius vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_frobenius_checks(), direct_count=100)
    if proof.name == "bls-fp12-square":
        if json.loads((output / "bls-fp12-square-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-twelve field squaring artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp12-square-inputs.txt").read_bytes()).hexdigest() != BLS_FP12_SQUARE_VECTOR_DIGEST:
            raise ValueError("EthLib Fp12 squaring vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp12_square_checks(), direct_count=100)
    if proof.name == "bls-fp6-mul":
        if json.loads((output / "bls-fp6-mul-artifacts.json").read_text()) != artifacts:
            raise ValueError("BLS degree-six field multiplication artifacts differ from the linked build")
        if hashlib.sha256((output / "bls-fp6-mul-inputs.txt").read_bytes()).hexdigest() != BLS_FP6_MUL_VECTOR_DIGEST:
            raise ValueError("EthLib Fp6 multiplication vector digest differs")
        bridge = profile_test_evidence(output, proof.name, bls_fp6_mul_checks(), direct_count=100)
    if proof.name == "kzg-cell-indices":
        bridge = kzg_cell_indices_test_evidence(output, artifacts)
    if proof.name == "kzg-validate-g1":
        bridge = kzg_validate_g1_test_evidence(root, output)
    if proof.name == "bls-key-validate-point":
        bridge = bls_key_validate_point_test_evidence(root, output)
    if proof.name == "bls-key-validate":
        bridge = bls_key_validate_test_evidence(root, output)
    if proof.name == "bls-fp2-mul-fp":
        if json.loads((output / "bls-fp2-mul-fp-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError("BLS Fp2 scaling artifacts differ from the linked build")
        bridge = bls_fp2_mul_fp_test_evidence(output)
    if proof.name in {"bls-fp6-add", "bls-fp6-sub"}:
        if json.loads((output / f"{proof.name}-artifacts.json").read_text()) != json.loads(raw_json(artifacts)):
            raise ValueError(f"{proof.name} artifacts differ from the linked build")
        bridge = bls_fp6_test_evidence(output, proof)
    return {
        **PROOF_CHECKS, **bridge, "git_commit": commit(root),
        "source_closure_sha256": sha256(raw_json(source_hashes(root, proof))),
        "axiom_audit": passed, "artifacts": artifacts,
    }


def receipt_fields(root, build, selected_hash, proof=HMAC, replay=None, *, sources=None):
    if sources is not None and sources.root != root:
        raise ValueError("proof source reader belongs to a different checkout")
    source_hash = sha256(raw_json(sources.hashes(proof) if sources is not None else source_hashes(root, proof)))
    artifacts = (proof.check_artifacts or check_artifacts)(build, "llvm-nm", root)
    # Match the JSON representation read back from the producer and trusted receipts.
    receipt = {
        **PROOF_CHECKS, "schema": 1, "proof_id": "equal", "checked": True, "claims": proof.claims,
        "git_commit": commit(root), "source_closure_sha256": source_hash,
        "expected_manifest_sha256": selected_hash,
        "expected_statement_sha256": sha256(expected_statement(proof).encode()),
        "artifacts": json.loads(raw_json(artifacts)),
    }
    if proof.name == "keccak-256":
        receipt.update(keccak_claim_audits())
    if proof.name == "sha512-update":
        receipt.update(sha512_update_bridge_checks())
    if proof.name == "sha512-one-shot":
        receipt.update(sha512_one_shot_bridge_checks())
    if proof.name == "ed25519-sign":
        receipt.update(ed25519_sign_bridge_checks(root))
    if proof.name == "ed25519-verify":
        from ed25519_verify_evidence import bridge_checks
        receipt.update(bridge_checks(root))
    if proof.name == "ed25519-hash":
        receipt.update(ed25519_hash_bridge_checks(root))
    if proof.name == "ed25519-public-key":
        receipt.update(ed25519_public_key_bridge_checks(root))
    if proof.name == "ed25519-expand":
        receipt.update(expand_bridge_checks(root))
    if proof.name == "sha512-final":
        receipt.update(sha512_final_bridge_checks())
    if proof.name == "ed25519-fe-mul":
        receipt.update(ed25519_fe_mul_bridge_checks())
        receipt["rfc8032"] = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_fe_mul_equal"]["reference"]
    if proof.name == "ed25519-point-encode":
        receipt["rfc8032"] = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_point_encode_equal"]["reference"]
    if proof.name == "ed25519-point-double":
        receipt["rfc8032"] = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_point_double_equal"]["reference"]
    if proof.name == "ed25519-point-add":
        receipt["rfc8032"] = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_point_add_equal"]["reference"]
    if proof.name in {"ed25519-point-mul", "ed25519-point-decode"}:
        scope = json.loads((root / "lean/verification-scope.json").read_text())
        receipt["rfc8032"] = scope[proof.name.replace("-", "_") + "_equal"]["reference"]
    if proof.name == "ed25519-point-decode":
        from ed25519_point_decode_evidence import native_checks
        receipt.update(native_checks(build))
    if proof.name == "ed25519-fe-pow":
        receipt["rfc8032"] = json.loads((root / "lean/verification-scope.json").read_text())["ed25519_fe_pow_equal"]["reference"]
    if proof.name == "ed25519-fe-add":
        receipt.update(ed25519_add_bridge_checks())
    if proof.name == "ed25519-fe-sub":
        receipt.update(ed25519_sub_bridge_checks())
    if proof.name == "ed25519-fe-freeze":
        receipt.update(ed25519_freeze_bridge_checks())
    if proof.name == "ed25519-scalar-mul":
        receipt.update(ed25519_scalar_mul_bridge_checks())
    if proof.name == "ed25519-scalar-reduce":
        receipt.update(ed25519_scalar_reduce_bridge_checks())
    if proof.name == "ed25519-scalar-add":
        receipt.update(ed25519_scalar_add_bridge_checks())
    if proof.name == "bls-g1-neg":
        receipt.update(bls_g1_neg_bridge_checks())
    if proof.name == "bls-fp6-mul-v":
        receipt.update(bls_fp6_mul_v_checks())
    if proof.name == "kzg-shift-vals":
        receipt.update(kzg_shift_vals_checks())
    if proof.name == "poly1305-emit":
        from poly1305_emit_evidence import checks
        receipt.update(checks())
    if proof.name == "poly1305":
        from poly1305_mac_evidence import checks
        receipt.update(checks())

    if proof.name == "chacha20-aead-encrypt":
        from chacha20_aead_encrypt_evidence import checks
        receipt.update(checks())
    if proof.name == "chacha20-aead-decrypt":
        from chacha20_aead_decrypt_evidence import checks
        receipt.update(checks())
    if proof.name == "chacha20-xor":
        from chacha20_xor_evidence import checks
        receipt.update(checks())
    if proof.name == "chacha20-block":
        from chacha20_block_evidence import checks
        receipt.update(checks())
    if proof.name == "poly1305-blocks":
        from poly1305_blocks_evidence import checks
        receipt.update(checks())
    if proof.name == "poly1305-init":
        from poly1305_init_evidence import checks
        receipt.update(checks())
    if proof.name == "bls-fp2-mul":
        receipt.update(bls_fp2_mul_checks())
    if proof.name == "bls-fp2-square":
        receipt.update(bls_fp2_square_checks())
    if proof.name == "bls-fp2-inverse":
        receipt.update(bls_fp2_inverse_checks())
    if proof.name == "p256-ecdh":
        receipt.update(p256_ecdh_checks())
    if proof.name == "p256-point-load":
        receipt.update(p256_point_load_checks())
    if proof.name == "bls-fp2-sqrt":
        receipt.update(bls_fp2_sqrt_checks())
    if proof.name == "bls-g1-add-affine":
        receipt.update(bls_g1_add_affine_checks())
    if proof.name == "bls-fp6-inverse":
        receipt.update(bls_fp6_inverse_checks())
    if proof.name == "bls-fp12-inverse":
        receipt.update(bls_fp12_inverse_checks())
    if proof.name == "bls-fp12-mul":
        receipt.update(bls_fp12_mul_checks())
    if proof.name == "bls-fp12-cyclotomic-square":
        receipt.update(bls_fp12_cyclotomic_square_checks())
    if proof.name == "bls-fp12-mul-line":
        receipt.update(bls_fp12_mul_line_checks())
    if proof.name == "bls-final-exponentiation":
        receipt.update(bls_final_exponentiation_checks())
    if proof.name == "kzg-interpolate":
        receipt.update(kzg_interpolate_checks())
    if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
        receipt.update(kzg_compute_verify_cell_kzg_proof_batch_challenge_checks())
    if proof.name == "kzg-compute-challenge":
        receipt.update(kzg_compute_challenge_checks())
    if proof.name == "kzg-compute-blob-kzg-proof":
        receipt.update(kzg_compute_blob_kzg_proof_checks())
    if proof.name == "kzg-compute-kzg-proof":
        receipt.update(kzg_compute_kzg_proof_checks())
    if proof.name == "kzg-blob-to-kzg-commitment":
        receipt.update(kzg_blob_to_kzg_commitment_checks())
    if proof.name == "kzg-compute-cells-and-kzg-proofs":
        receipt.update(kzg_compute_cells_and_kzg_proofs_checks())
    if proof.name == "kzg-compute-cells":
        receipt.update(kzg_compute_cells_checks())
    if proof.name == "kzg-extended-cells":
        receipt.update(kzg_extended_cells_checks())
    if proof.name == "kzg-coset-fft":
        receipt.update(kzg_coset_fft_checks())
    if proof.name == "kzg-eval-to-coeff":
        receipt.update(kzg_eval_to_coeff_checks())
    if proof.name == "kzg-g1-lincomb":
        receipt.update(kzg_g1_lincomb_checks())
    if proof.name == "kzg-g1-fft":
        receipt.update(kzg_g1_fft_checks())
    if proof.name == "kzg-fft":
        receipt.update(kzg_fft_checks())
    if proof.name == "kzg-fk20":
        receipt.update(kzg_fk20_checks())
    if proof.name == "kzg-proof-impl":
        receipt.update(kzg_proof_impl_checks())
    if proof.name == "kzg-evaluate":
        receipt.update(kzg_evaluate_checks())
    if proof.name == "kzg-quotient-in-domain":
        receipt.update(kzg_quotient_in_domain_checks())
    if proof.name == "kzg-batch-inverse":
        receipt.update(kzg_batch_inverse_checks())
    if proof.name == "bls-key-cache-fill":
        receipt.update(bls_key_cache_fill_checks())
    if proof.name == "bls-eth-aggregate-pubkeys":
        receipt.update(bls_eth_aggregate_pubkeys_checks())
    if proof.name == "bls-aggregate-keys":
        receipt.update(bls_aggregate_keys_checks())
    if proof.name == "bls-sk-to-pk":
        receipt.update(bls_sk_to_pk_checks())
    if proof.name == "bls-iso-map-g2":
        receipt.update(bls_iso_map_g2_checks())
    if proof.name == "bls-swu-g":
        receipt.update(bls_swu_g_checks())
    if proof.name == "bls-fp12-cyclotomic-pow":
        receipt.update(bls_fp12_cyclotomic_pow_checks())
    if proof.name == "bls-fp12-frobenius":
        receipt.update(bls_fp12_frobenius_checks())
    if proof.name == "bls-fp12-square":
        receipt.update(bls_fp12_square_checks())
    if proof.name == "bls-fp6-mul":
        receipt.update(bls_fp6_mul_checks())
    if proof.name == "bls-g1-affine":
        receipt.update(bls_g1_affine_checks())
    if proof.name == "bls-g2-affine":
        receipt.update(bls_g2_affine_checks())
    if proof.name == "bls-g2-compress":
        receipt.update(bls_g2_compress_checks())
    if proof.name == "bls-psi2":
        receipt.update(bls_psi2_checks())
    if proof.name == "bls-psi":
        receipt.update(bls_psi_checks())
    if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
        receipt.update(bls_g2_group_checks(proof))
    if proof.name == "kzg-cell-indices":
        receipt.update(kzg_cell_indices_checks())
    if proof.name == "kzg-validate-g1":
        receipt.update(kzg_validate_g1_checks(root))
    if proof.name == "bls-key-validate-point":
        receipt.update(bls_key_validate_point_checks(root))
    if proof.name == "bls-key-validate":
        receipt.update(bls_key_validate_checks(root))
    if proof.name == "bls-fp2-mul-fp":
        receipt.update(bls_fp2_mul_fp_checks())
    if proof.name in {"bls-fp6-add", "bls-fp6-sub"}:
        receipt.update(bls_fp6_checks())
    if proof.name == "kzg-bit-reversal":
        receipt.update(kzg_bit_reversal_bridge_checks())
    if proof.name == "kzg-domain":
        receipt.update(kzg_domain_bridge_checks())
    if proof.name == "p256-point-add":
        receipt.update(point_add_bridge_checks())
    if proof.name == "p256-point-mul":
        receipt.update(point_mul_bridge_checks())
    if proof.name == "p256-public-key":
        receipt.update(public_key_bridge_checks())
    if replay is not None:
        identity, scope, scope_v2 = replay_keys(root, proof, build)
        if not replay_evidence.matches(replay, proof.name, identity, scope, scope_v2):
            raise ValueError(f"{proof.name} replay origin differs from these proof inputs")
        receipt["replay_origin"] = replay
    return receipt


def ed25519_sign_bridge_checks(root):
    from ed25519_sign_evidence import bridge_checks
    return bridge_checks(root)


def checked_receipt(root, build, selected, selected_hash, support, proof=HMAC, index=None):
    if type(support) is not dict or set(support.get("axiom_audit", [])) != proof.theorems:
        raise ValueError(f"{proof.name} proof evidence is missing a theorem audit")
    replay = support.get("replay_origin")
    if isinstance(proof, (Fp2CompatProof, KzgBatchProof)) and replay is not None:
        raise ValueError(f"{proof.name} requires a fresh kernel replay")
    if replay is not None:
        if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp2-mul-fp", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "keccak-256", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
            raise ValueError(f"{proof.name} requires fresh kernel replay for this build")
        identity, scope, scope_v2 = replay_keys(root, proof, build)
        replay_evidence.verify(replay, proof.name, identity, index or {}, scope, scope_v2)
    result = receipt_fields(root, build, selected_hash, proof, replay)
    from ed25519_verify_evidence import bridge_checks as ed25519_verify_checks
    from poly1305_init_evidence import checks as poly1305_init_checks
    from poly1305_emit_evidence import checks as poly1305_emit_checks
    from poly1305_blocks_evidence import checks as poly1305_blocks_checks
    from poly1305_mac_evidence import checks as poly1305_mac_checks
    from chacha20_block_evidence import checks as chacha20_block_checks
    from chacha20_xor_evidence import checks as chacha20_xor_checks
    from chacha20_aead_encrypt_evidence import checks as chacha20_aead_encrypt_checks
    from chacha20_aead_decrypt_evidence import checks as chacha20_aead_decrypt_checks
    bridge_keys = (tuple(chacha20_aead_decrypt_checks()) if proof.name == "chacha20-aead-decrypt" else
                   tuple(chacha20_aead_encrypt_checks()) if proof.name == "chacha20-aead-encrypt" else
                   tuple(chacha20_xor_checks()) if proof.name == "chacha20-xor" else
                   tuple(chacha20_block_checks()) if proof.name == "chacha20-block" else
                   tuple(poly1305_mac_checks()) if proof.name == "poly1305" else
                   tuple(poly1305_blocks_checks()) if proof.name == "poly1305-blocks" else
                   tuple(poly1305_emit_checks()) if proof.name == "poly1305-emit" else
                   tuple(poly1305_init_checks()) if proof.name == "poly1305-init" else
                   tuple(ed25519_verify_checks(root)) if proof.name == "ed25519-verify" else
                   tuple(keccak_claim_audits()) if proof.name == "keccak-256" else
                   tuple(ed25519_sign_bridge_checks(root)) if proof.name == "ed25519-sign" else
                   tuple(ed25519_hash_bridge_checks(root)) if proof.name == "ed25519-hash" else
                   tuple(ed25519_public_key_bridge_checks(root)) if proof.name == "ed25519-public-key" else
                   tuple(expand_bridge_checks(root)) if proof.name == "ed25519-expand" else
                   tuple(sha512_update_bridge_checks()) if proof.name == "sha512-update" else
                   tuple(sha512_one_shot_bridge_checks()) if proof.name == "sha512-one-shot" else
                   tuple(sha512_final_bridge_checks()) if proof.name == "sha512-final" else
                   tuple(ed25519_fe_mul_bridge_checks()) if proof.name == "ed25519-fe-mul" else
                   tuple(ed25519_add_bridge_checks()) if proof.name == "ed25519-fe-add" else
                   tuple(ed25519_sub_bridge_checks()) if proof.name == "ed25519-fe-sub" else
                   tuple(ed25519_freeze_bridge_checks()) if proof.name == "ed25519-fe-freeze" else
                   tuple(ed25519_scalar_mul_bridge_checks()) if proof.name == "ed25519-scalar-mul" else
                   tuple(ed25519_scalar_reduce_bridge_checks()) if proof.name == "ed25519-scalar-reduce" else
                   tuple(ed25519_scalar_add_bridge_checks()) if proof.name == "ed25519-scalar-add" else
                   tuple(bls_g1_neg_bridge_checks()) if proof.name == "bls-g1-neg" else
                   tuple(bls_fp6_mul_v_checks()) if proof.name == "bls-fp6-mul-v" else
                   tuple(bls_fp2_mul_checks()) if proof.name == "bls-fp2-mul" else
                   tuple(bls_fp2_square_checks()) if proof.name == "bls-fp2-square" else
                   tuple(kzg_shift_vals_checks()) if proof.name == "kzg-shift-vals" else
                   tuple(bls_fp2_inverse_checks()) if proof.name == "bls-fp2-inverse" else
                   tuple(p256_ecdh_checks()) if proof.name == "p256-ecdh" else
                   tuple(p256_point_load_checks()) if proof.name == "p256-point-load" else
                   tuple(bls_fp2_sqrt_checks()) if proof.name == "bls-fp2-sqrt" else
                   tuple(bls_g1_add_affine_checks()) if proof.name == "bls-g1-add-affine" else
                   tuple(bls_fp6_inverse_checks()) if proof.name == "bls-fp6-inverse" else
                   tuple(bls_fp12_inverse_checks()) if proof.name == "bls-fp12-inverse" else
                   tuple(bls_fp12_mul_checks()) if proof.name == "bls-fp12-mul" else
                   tuple(bls_fp12_cyclotomic_square_checks()) if proof.name == "bls-fp12-cyclotomic-square" else
                   tuple(bls_fp12_mul_line_checks()) if proof.name == "bls-fp12-mul-line" else
                   tuple(bls_final_exponentiation_checks()) if proof.name == "bls-final-exponentiation" else
                   tuple(kzg_interpolate_checks()) if proof.name == "kzg-interpolate" else
                   tuple(kzg_compute_verify_cell_kzg_proof_batch_challenge_checks()) if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge" else
                   tuple(kzg_compute_challenge_checks()) if proof.name == "kzg-compute-challenge" else
                   tuple(kzg_compute_blob_kzg_proof_checks()) if proof.name == "kzg-compute-blob-kzg-proof" else
                   tuple(kzg_compute_kzg_proof_checks()) if proof.name == "kzg-compute-kzg-proof" else
                   tuple(kzg_blob_to_kzg_commitment_checks()) if proof.name == "kzg-blob-to-kzg-commitment" else
                   tuple(kzg_compute_cells_and_kzg_proofs_checks()) if proof.name == "kzg-compute-cells-and-kzg-proofs" else
                   tuple(kzg_compute_cells_checks()) if proof.name == "kzg-compute-cells" else
                   tuple(kzg_extended_cells_checks()) if proof.name == "kzg-extended-cells" else
                   tuple(kzg_coset_fft_checks()) if proof.name == "kzg-coset-fft" else
                   tuple(kzg_eval_to_coeff_checks()) if proof.name == "kzg-eval-to-coeff" else
                   tuple(kzg_g1_lincomb_checks()) if proof.name == "kzg-g1-lincomb" else
                   tuple(kzg_g1_fft_checks()) if proof.name == "kzg-g1-fft" else
                   tuple(kzg_fft_checks()) if proof.name == "kzg-fft" else
                   tuple(kzg_fk20_checks()) if proof.name == "kzg-fk20" else
                   tuple(kzg_proof_impl_checks()) if proof.name == "kzg-proof-impl" else
                   tuple(kzg_evaluate_checks()) if proof.name == "kzg-evaluate" else
                   tuple(kzg_quotient_in_domain_checks()) if proof.name == "kzg-quotient-in-domain" else
                   tuple(kzg_batch_inverse_checks()) if proof.name == "kzg-batch-inverse" else
                   tuple(bls_key_cache_fill_checks()) if proof.name == "bls-key-cache-fill" else
                   tuple(bls_eth_aggregate_pubkeys_checks()) if proof.name == "bls-eth-aggregate-pubkeys" else
                   tuple(bls_aggregate_keys_checks()) if proof.name == "bls-aggregate-keys" else
                   tuple(bls_sk_to_pk_checks()) if proof.name == "bls-sk-to-pk" else
                   tuple(bls_iso_map_g2_checks()) if proof.name == "bls-iso-map-g2" else
                   tuple(bls_swu_g_checks()) if proof.name == "bls-swu-g" else
                   tuple(bls_fp12_cyclotomic_pow_checks()) if proof.name == "bls-fp12-cyclotomic-pow" else
                   tuple(bls_fp12_frobenius_checks()) if proof.name == "bls-fp12-frobenius" else
                   tuple(bls_fp12_square_checks()) if proof.name == "bls-fp12-square" else
                   tuple(bls_fp6_mul_checks()) if proof.name == "bls-fp6-mul" else
                   tuple(bls_g1_affine_checks()) if proof.name == "bls-g1-affine" else
                   tuple(bls_g2_affine_checks()) if proof.name == "bls-g2-affine" else
                   tuple(bls_g2_compress_checks()) if proof.name == "bls-g2-compress" else
                   tuple(bls_psi_checks()) if proof.name == "bls-psi" else
                   tuple(bls_g2_group_checks(proof)) if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"} else
                   tuple(bls_psi2_checks()) if proof.name == "bls-psi2" else
                   tuple(kzg_cell_indices_checks()) if proof.name == "kzg-cell-indices" else
                   tuple(kzg_validate_g1_checks(root)) if proof.name == "kzg-validate-g1" else
                   tuple(bls_key_validate_point_checks(root)) if proof.name == "bls-key-validate-point" else
                   tuple(bls_key_validate_checks(root)) if proof.name == "bls-key-validate" else
                   tuple(bls_fp2_mul_fp_checks()) if proof.name == "bls-fp2-mul-fp" else
                   tuple(bls_fp6_checks()) if proof.name in {"bls-fp6-add", "bls-fp6-sub"} else
                   tuple(kzg_bit_reversal_bridge_checks()) if proof.name == "kzg-bit-reversal" else
                   tuple(kzg_domain_bridge_checks()) if proof.name == "kzg-domain" else
                   tuple(point_add_bridge_checks()) if proof.name == "p256-point-add" else
                   tuple(point_mul_bridge_checks()) if proof.name == "p256-point-mul" else
                   tuple(public_key_bridge_checks()) if proof.name == "p256-public-key" else ())
    for key in (*PROOF_CHECKS, *bridge_keys, "git_commit", "source_closure_sha256", "artifacts"):
        if support.get(key) != result[key]:
            raise ValueError(f"{proof.name} proof evidence differs: {key}")
    if selected["source_closure_sha256"] != result["source_closure_sha256"]:
        raise ValueError(f"{proof.name} pin and receipt cover different sources")
    return result


def validate_receipt(root, build, result, proof=HMAC, *, sources=None):
    if type(result) is not dict or type(result.get("schema")) is not int or result.get("checked") is not True:
        raise ValueError(f"invalid {proof.name} proof receipt")
    if isinstance(proof, (Fp2CompatProof, KzgBatchProof)) and result.get("replay_origin") is not None:
        raise ValueError(f"{proof.name} requires fresh replay")
    pin = result.get("expected_manifest_sha256")
    if not isinstance(pin, str) or re.fullmatch(r"[a-f0-9]{64}", pin) is None:
        raise ValueError(f"{proof.name} proof receipt lacks the external pin")
    if proof.name in {"p256-ecdh", "p256-point-load", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "keccak-256", "ed25519-sign", "ed25519-verify", "kzg-cell-indices", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"} and "replay_origin" in result:
        raise ValueError(f"{proof.name} requires fresh kernel replay for this build")
    if result != receipt_fields(root, build, pin, proof, result.get("replay_origin"), sources=sources):
        raise ValueError(f"{proof.name} proof receipt does not match this build")
    return {target: set(claim["theorems"]) for target, claim in proof.claims.items()}


def main():
    try:
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 512 * 1024 * 1024
        if (hard == resource.RLIM_INFINITY or target <= hard) and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    except Exception:
        pass
    if "--hmac-key" in sys.argv[1:]:
        from hmac_key_equal import main as hmac_key_main
        return hmac_key_main([arg for arg in sys.argv[1:] if arg != "--hmac-key"])
    if "--hmac-entry" in sys.argv:
        from hmac_entry_equal import main as hmac_entry_main
        return hmac_entry_main([arg for arg in sys.argv[1:] if arg != "--hmac-entry"])
    if "--aes128-sbox" in sys.argv[1:]:
        from aes128_sbox_equal import main as aes128_sbox_main
        return aes128_sbox_main([arg for arg in sys.argv[1:] if arg != "--aes128-sbox"])
    if "--aes128-bitslice" in sys.argv[1:]:
        from aes128_bitslice_equal import main as aes128_bitslice_main
        return aes128_bitslice_main([arg for arg in sys.argv[1:] if arg != "--aes128-bitslice"])
    if "--aes128-mix" in sys.argv[1:]:
        from aes128_mix_equal import main as aes128_mix_main
        return aes128_mix_main([arg for arg in sys.argv[1:] if arg != "--aes128-mix"])
    if "--aes128-encrypt4" in sys.argv[1:]:
        from aes128_encrypt4_equal import main as aes128_encrypt4_main
        return aes128_encrypt4_main([arg for arg in sys.argv[1:] if arg != "--aes128-encrypt4"])
    if "--aes128-expand" in sys.argv[1:]:
        from aes128_expand_equal import main as aes128_expand_main
        return aes128_expand_main([arg for arg in sys.argv[1:] if arg != "--aes128-expand"])
    if "--hkdf-extract" in sys.argv[1:]:
        from hkdf_extract_equal import main as hkdf_extract_main
        return hkdf_extract_main([arg for arg in sys.argv[1:] if arg != "--hkdf-extract"])
    if "--hkdf-expand" in sys.argv[1:]:
        from hkdf_expand_equal import main as hkdf_expand_main
        return hkdf_expand_main([arg for arg in sys.argv[1:] if arg != "--hkdf-expand"])
    if "--hmac-finish" in sys.argv:
        from hmac_finish_equal import main as hmac_finish_main
        return hmac_finish_main([arg for arg in sys.argv[1:] if arg != "--hmac-finish"])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "report", "check", "verify", "probe-replay"))
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--hmac", dest="proof", action="store_const", const=HMAC)
    selection.add_argument("--hkdf", dest="proof", action="store_const", const=HKDF)
    selection.add_argument("--keccak", dest="proof", action="store_const", const=KECCAK)
    selection.add_argument("--aead-encrypt", dest="proof", action="store_const", const=AEAD_ENCRYPT)
    selection.add_argument("--aead-decrypt", dest="proof", action="store_const", const=AEAD_DECRYPT)
    selection.add_argument("--chacha", "--chacha-xor", dest="proof", action="store_const", const=CHACHA)
    selection.add_argument("--chacha-block", dest="proof", action="store_const", const=CHACHA_BLOCK)
    selection.add_argument("--poly1305-emit", dest="proof", action="store_const", const=POLY1305_EMIT)
    selection.add_argument("--poly1305-blocks", dest="proof", action="store_const", const=POLY1305_BLOCKS)
    selection.add_argument("--poly1305-init", dest="proof", action="store_const", const=POLY1305_INIT)
    selection.add_argument("--poly1305", dest="proof", action="store_const", const=POLY1305)
    selection.add_argument("--aead", dest="proof", action="store_const", const=CHACHA20_POLY1305)
    selection.add_argument("--ctr", dest="proof", action="store_const", const=CTR)
    selection.add_argument("--aes-core", dest="proof", action="store_const", const=AES_CORE)
    selection.add_argument("--aes-ghash", dest="proof", action="store_const", const=AES_GHASH)
    selection.add_argument("--aes-gcm-ae", dest="proof", action="store_const", const=AES_GCM_AE)
    selection.add_argument("--aes-gcm-ad", dest="proof", action="store_const", const=AES_GCM_AD)
    selection.add_argument("--sha512-init", dest="proof", action="store_const", const=SHA512_INIT)
    selection.add_argument("--x25519-cswap", dest="proof", action="store_const", const=X25519_CSWAP)
    selection.add_argument("--kzg-cell-indices", dest="proof", action="store_const", const=KZG_CELL_INDICES)
    selection.add_argument("--x25519-add", dest="proof", action="store_const", const=X25519_ADD)
    selection.add_argument("--ed25519-fe-add", dest="proof", action="store_const", const=ED25519_FE_ADD)
    selection.add_argument("--ed25519-fe-freeze", dest="proof", action="store_const", const=ED25519_FE_FREEZE)
    selection.add_argument("--x25519-sub", dest="proof", action="store_const", const=X25519_SUB)
    selection.add_argument("--ed25519-fe-sub", dest="proof", action="store_const", const=ED25519_FE_SUB)
    selection.add_argument("--bls-g1-neg", dest="proof", action="store_const", const=BLS_G1_NEG)
    selection.add_argument("--bls-g1-mul", dest="proof", action="store_const", const=BLS_G1_MUL)
    selection.add_argument("--bls-g1-in-subgroup", dest="proof", action="store_const", const=BLS_G1_IN_SUBGROUP)
    selection.add_argument("--bls-g1-decode", dest="proof", action="store_const", const=BLS_G1_DECODE)
    selection.add_argument("--kzg-validate-g1", dest="proof", action="store_const",
                           const=KZG_VALIDATE_G1)
    selection.add_argument("--bls-key-validate-point", dest="proof", action="store_const",
                           const=BLS_KEY_VALIDATE_POINT)
    selection.add_argument("--bls-key-validate", dest="proof", action="store_const",
                           const=BLS_KEY_VALIDATE)
    selection.add_argument("--bls-g1-uncompress", dest="proof", action="store_const", const=BLS_G1_UNCOMPRESS)
    selection.add_argument("--bls-g1-double", dest="proof", action="store_const", const=BLS_G1_DOUBLE)
    selection.add_argument("--bls-g1-add", dest="proof", action="store_const", const=BLS_G1_ADD)
    selection.add_argument("--bls-g1-add-select", dest="proof", action="store_const", const=BLS_G1_ADD_SELECT)
    selection.add_argument("--bls-g1-add-affine", dest="proof", action="store_const", const=BLS_G1_ADD_AFFINE)
    selection.add_argument("--bls-g2-add", dest="proof", action="store_const", const=BLS_G2_ADD)
    selection.add_argument("--bls-g2-double", dest="proof", action="store_const", const=BLS_G2_DOUBLE)
    selection.add_argument("--bls-g2-neg", dest="proof", action="store_const", const=BLS_G2_NEG)
    selection.add_argument("--bls-fp-neg", dest="proof", action="store_const", const=BLS_FP_NEG)
    selection.add_argument("--bls-fp-sub", dest="proof", action="store_const", const=BLS_FP_SUB)
    selection.add_argument("--bls-fp-add", dest="proof", action="store_const", const=BLS_FP_ADD)
    selection.add_argument("--bls-fp2-add-compat", dest="proof", action="store_const", const=BLS_FP2_ADD_COMPAT)
    selection.add_argument("--bls-fp2-sub-compat", dest="proof", action="store_const", const=BLS_FP2_SUB_COMPAT)
    selection.add_argument("--bls-fp2-mul-nr-compat", dest="proof", action="store_const", const=BLS_FP2_MUL_NR_COMPAT)
    selection.add_argument("--bls-fp2-neg-legacy", dest="proof", action="store_const", const=BLS_FP2_NEG_LEGACY)
    selection.add_argument("--bls-fp2-add", dest="proof", action="store_const", const=BLS_FP2_ADD)
    selection.add_argument("--bls-fp2-sub", dest="proof", action="store_const", const=BLS_FP2_SUB)
    selection.add_argument("--bls-fp2-neg", dest="proof", action="store_const", const=BLS_FP2_NEG)
    selection.add_argument("--bls-fp6-neg", dest="proof", action="store_const", const=BLS_FP6_NEG)
    selection.add_argument("--bls-fp12-conjugate", dest="proof", action="store_const", const=BLS_FP12_CONJUGATE)
    selection.add_argument("--bls-fp2-mul-nr", dest="proof", action="store_const", const=BLS_FP2_MUL_NR)
    selection.add_argument("--p256-mod-mul", dest="proof", action="store_const", const=P256_MOD_MUL)
    selection.add_argument("--secp256k1-mod-mul", dest="proof", action="store_const", const=SECP256K1_MOD_MUL)
    selection.add_argument("--bls-fp-mul", dest="proof", action="store_const", const=BLS_FP_MUL)
    selection.add_argument("--bls-fp-add-standard", dest="proof", action="store_const", const=BLS_FP_ADD_STANDARD)
    selection.add_argument("--bls-fp-mul-standard", dest="proof", action="store_const", const=BLS_FP_MUL_STANDARD)
    selection.add_argument("--bls-fp-sub-standard", dest="proof", action="store_const", const=BLS_FP_SUB_STANDARD)
    selection.add_argument("--bls-fp2-mul", dest="proof", action="store_const", const=BLS_FP2_MUL)
    selection.add_argument("--bls-fp2-square", dest="proof", action="store_const", const=BLS_FP2_SQUARE)
    selection.add_argument("--bls-fp2-mul-fp", dest="proof", action="store_const", const=BLS_FP2_MUL_FP)
    selection.add_argument("--bls-fp-canonical", dest="proof", action="store_const", const=BLS_FP_CANONICAL)
    selection.add_argument("--bls-fp-pow", dest="proof", action="store_const", const=BLS_FP_POW)
    selection.add_argument("--bls-fp-inverse", dest="proof", action="store_const", const=BLS_FP_INVERSE)
    selection.add_argument("--bls-fp2-inverse", dest="proof", action="store_const", const=BLS_FP2_INVERSE)
    selection.add_argument("--bls-g1-affine", dest="proof", action="store_const", const=BLS_G1_AFFINE)
    selection.add_argument("--bls-g1-compress", dest="proof", action="store_const", const=BLS_G1_COMPRESS)
    selection.add_argument("--bls-g2-compress", dest="proof", action="store_const", const=BLS_G2_COMPRESS)
    selection.add_argument("--bls-g2-affine", dest="proof", action="store_const", const=BLS_G2_AFFINE)
    selection.add_argument("--bls-psi2", dest="proof", action="store_const", const=BLS_PSI2)
    selection.add_argument("--bls-psi", dest="proof", action="store_const", const=BLS_PSI)
    selection.add_argument("--bls-fp6-inverse", dest="proof", action="store_const", const=BLS_FP6_INVERSE)
    selection.add_argument("--bls-fp12-inverse", dest="proof", action="store_const", const=BLS_FP12_INVERSE)
    selection.add_argument("--bls-fp2-sqrt", dest="proof", action="store_const", const=BLS_FP2_SQRT)
    selection.add_argument("--bls-fp-from-bytes", dest="proof", action="store_const", const=BLS_FP_FROM_BYTES)
    selection.add_argument("--bls-fp-to-bytes", dest="proof", action="store_const", const=BLS_FP_TO_BYTES)
    selection.add_argument("--bls-fp-sign-bit", dest="proof", action="store_const", const=BLS_FP_SIGN_BIT)
    selection.add_argument("--bls-fp2-sign-bit", dest="proof", action="store_const", const=BLS_FP2_SIGN_BIT)
    selection.add_argument("--bls-fp2-sgn0", dest="proof", action="store_const", const=BLS_FP2_SGN0)
    selection.add_argument("--bls-fp-from-bytes64", dest="proof", action="store_const", const=BLS_FP_FROM_BYTES64)
    selection.add_argument("--bls-fp-sqrt", dest="proof", action="store_const", const=BLS_FP_SQRT)
    selection.add_argument("--bls-fp6-mul-v", dest="proof", action="store_const", const=BLS_FP6_MUL_V)
    selection.add_argument("--bls-fp6-mul", dest="proof", action="store_const", const=BLS_FP6_MUL)
    selection.add_argument("--bls-fp12-mul", dest="proof", action="store_const", const=BLS_FP12_MUL)
    selection.add_argument("--bls-fp12-square", dest="proof", action="store_const", const=BLS_FP12_SQUARE)
    selection.add_argument("--bls-fp12-mul-line", dest="proof", action="store_const", const=BLS_FP12_MUL_LINE)
    selection.add_argument("--bls-fp12-cyclotomic-square", dest="proof", action="store_const", const=BLS_FP12_CYCLOTOMIC_SQUARE)
    selection.add_argument("--bls-final-exponentiation", dest="proof", action="store_const", const=BLS_FINAL_EXPONENTIATION)
    selection.add_argument("--bls-swu-g", dest="proof", action="store_const", const=BLS_SWU_G)
    selection.add_argument("--bls-fp12-cyclotomic-pow", dest="proof", action="store_const", const=BLS_FP12_CYCLOTOMIC_POW)
    selection.add_argument("--bls-fp12-frobenius", dest="proof", action="store_const", const=BLS_FP12_FROBENIUS)
    selection.add_argument("--kzg-fr-canonical", dest="proof", action="store_const", const=KZG_FR_CANONICAL)
    selection.add_argument("--bls-fp6-sub", dest="proof", action="store_const", const=BLS_FP6_SUB)
    selection.add_argument("--bls-fp6-add", dest="proof", action="store_const", const=BLS_FP6_ADD)
    selection.add_argument("--kzg-fr-sub", dest="proof", action="store_const", const=KZG_FR_SUB)
    selection.add_argument("--kzg-fr-add", dest="proof", action="store_const", const=KZG_FR_ADD)
    selection.add_argument("--kzg-fr-mul", dest="proof", action="store_const", const=KZG_FR_MUL)
    selection.add_argument("--kzg-fr-from-digest", dest="proof", action="store_const", const=KZG_FR_FROM_DIGEST)
    selection.add_argument("--kzg-fr-inverse", dest="proof", action="store_const", const=KZG_FR_INVERSE)
    selection.add_argument("--kzg-roots-of-unity", dest="proof", action="store_const", const=KZG_ROOTS_OF_UNITY)
    selection.add_argument("--kzg-shift-vals", dest="proof", action="store_const", const=KZG_SHIFT_VALS)
    selection.add_argument("--kzg-fr-pow", dest="proof", action="store_const", const=KZG_FR_POW)
    selection.add_argument("--kzg-fr-to-bytes", dest="proof", action="store_const", const=KZG_FR_TO_BYTES)
    selection.add_argument("--kzg-fr-from-bytes", dest="proof", action="store_const", const=KZG_FR_FROM_BYTES)
    selection.add_argument("--bls-secret-key", dest="proof", action="store_const", const=BLS_SECRET_KEY)
    selection.add_argument("--kzg-blob-to-poly", dest="proof", action="store_const", const=KZG_BLOB_TO_POLY)
    selection.add_argument("--kzg-challenge", dest="proof", action="store_const", const=KZG_CHALLENGE)
    selection.add_argument("--kzg-cell-challenge", dest="proof", action="store_const", const=KZG_CELL_CHALLENGE)
    selection.add_argument("--kzg-fr-from-u64", dest="proof", action="store_const", const=KZG_FR_FROM_U64)
    for name, proof in MODULAR_PROOFS.items():
        selection.add_argument("--" + name, dest="proof", action="store_const", const=proof)
    selection.add_argument("--x25519-mul-a24", dest="proof", action="store_const", const=X25519_MUL_A24)
    selection.add_argument("--x25519-invert", dest="proof", action="store_const", const=X25519_INVERT)
    selection.add_argument("--x25519-mul", dest="proof", action="store_const", const=X25519_MUL)
    selection.add_argument("--x25519", dest="proof", action="store_const", const=X25519)
    selection.add_argument("--ed25519-scalar-mul", dest="proof", action="store_const", const=ED25519_SCALAR_MUL)
    selection.add_argument("--ed25519-scalar-reduce", dest="proof", action="store_const", const=ED25519_SCALAR_REDUCE)
    selection.add_argument("--ed25519-point-encode", dest="proof", action="store_const", const=ED25519_POINT_ENCODE)
    selection.add_argument("--ed25519-point-double", dest="proof", action="store_const", const=ED25519_POINT_DOUBLE)
    selection.add_argument("--ed25519-point-add", dest="proof", action="store_const", const=ED25519_POINT_ADD)
    selection.add_argument("--ed25519-expand", dest="proof", action="store_const", const=ED25519_EXPAND)
    selection.add_argument("--ed25519-point-mul", dest="proof", action="store_const", const=ED25519_POINT_MUL)
    selection.add_argument("--ed25519-point-decode", dest="proof", action="store_const", const=ED25519_POINT_DECODE)
    selection.add_argument("--ed25519-fe-pow", dest="proof", action="store_const", const=ED25519_FE_POW)
    selection.add_argument("--ed25519-sign", dest="proof", action="store_const", const=ED25519_SIGN)
    selection.add_argument("--ed25519-verify", dest="proof", action="store_const", const=ED25519_VERIFY)
    selection.add_argument("--ed25519-hash", dest="proof", action="store_const", const=ED25519_HASH)
    selection.add_argument("--ed25519-public-key", dest="proof", action="store_const", const=ED25519_PUBLIC_KEY)
    selection.add_argument("--sha512-one-shot", dest="proof", action="store_const", const=SHA512_ONE_SHOT)
    selection.add_argument("--sha512-blocks", dest="proof", action="store_const", const=SHA512_BLOCKS)
    selection.add_argument("--sha512-update", dest="proof", action="store_const", const=SHA512_UPDATE)
    selection.add_argument("--sha512-final", dest="proof", action="store_const", const=SHA512_FINAL)
    selection.add_argument("--ed25519-fe-mul", dest="proof", action="store_const", const=ED25519_FE_MUL)
    selection.add_argument("--kzg-fr-neg", dest="proof", action="store_const", const=KZG_FR_NEG)
    selection.add_argument("--kzg-domain", dest="proof", action="store_const", const=KZG_DOMAIN)
    selection.add_argument("--kzg-bit-reversal", dest="proof", action="store_const", const=KZG_BIT_REVERSAL)
    parser.set_defaults(proof=HMAC)
    parser.add_argument("--trusted-manifest", type=Path)
    parser.add_argument("--trusted-sha256")
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--replay-dir", type=Path, default=os.environ.get("ASM_CRYPTO_REPLAY_DIR"))
    parser.add_argument("--verified-replay-dir", type=Path, default=os.environ.get("VERIFIED_REPLAY_DIR"))
    for name in ("candidate", "evidence", "build", "output"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    proof = args.proof
    replay_path = args.replay or (args.replay_dir / f"{proof.name}.json" if args.replay_dir else None)
    if isinstance(proof, KzgBatchProof) and replay_path is not None and args.action == "check":
        parser.error(f"{proof.name} requires fresh kernel replay for this build")
    if args.action == "probe-replay":
        output = args.output or replay_path
        if output is None:
            parser.error("probe-replay requires an output path")
        output.unlink(missing_ok=True)
        try:
            index = json.loads((ROOT / "build" / replay_evidence.BASELINE).read_bytes())
            prior = replay_evidence.lookup(index, proof.name, *replay_keys(ROOT, proof))
        except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as err:
            print(f"No reusable Lean checks for {proof.name}: {err}")
            return
        if prior is not None:
            output.write_bytes(raw_json(prior))
            print(f"{proof.name}: matched protected verifier run {prior['run_id']}")
        return
    if args.action == "verify":
        if not all((args.candidate, args.evidence, args.build, args.output, args.trusted_manifest, args.trusted_sha256)):
            parser.error("verify requires the candidate, external pin, CI evidence, build and receipt output")
        root = args.candidate.resolve()
        if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "ed25519-sign", "ed25519-verify", "kzg-shift-vals", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"} and (
                root == ROOT or args.trusted_manifest.resolve().is_relative_to(root)):
            parser.error(f"{proof.name} verification requires a separate verifier and external manifest")
        selected = validate_manifest(root, args.trusted_manifest.read_bytes(), args.trusted_sha256, proof)
        support = json.loads((args.evidence / proof.support).read_text())
        if isinstance(proof, (Fp2CompatProof, KzgBatchProof)):
            if root == ROOT or args.trusted_manifest.resolve().is_relative_to(root):
                parser.error(f"{proof.name} verification requires a separate verifier and external pin")
            if support != evidence(root, args.build, args.evidence, proof):
                raise ValueError(f"{proof.name} supporting logs differ")
        if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "bls-fp2-mul-fp", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"} and support != json.loads(raw_json(evidence(root, args.build, args.evidence, proof))):
            raise ValueError(f"{proof.name} supporting evidence differs from its audit, kernel and native logs")
        index = None
        if isinstance(support, dict) and support.get("replay_origin") is not None:
            if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp2-mul-fp", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "keccak-256", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
                raise ValueError(f"{proof.name} requires fresh kernel replay for this build")
            index = json.loads(Path(os.environ["VERIFIED_REPLAY_INDEX"]).read_bytes())
        elif proof.name in {"sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "keccak-256", "x25519-add", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify"} and support != evidence(root, args.build, args.evidence, proof):
            raise ValueError(f"{proof.name} supporting evidence differs from the audit and replay logs")
        if proof.name in {"kzg-cell-indices", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge"}:
            fresh_kzg_scalar_replay(root, args.build, selected["expected_statement"], support, proof, args.evidence)
        if proof.name == "kzg-shift-vals":
            fresh_kzg_shift_vals_replay(root, args.build, selected["expected_statement"], support, replay_native=True)
        if proof.name == "poly1305-emit":
            from poly1305_emit_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "poly1305":
            from poly1305_mac_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)

        if proof.name == "chacha20-aead-encrypt":
            from chacha20_aead_encrypt_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "chacha20-aead-decrypt":
            from chacha20_aead_decrypt_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "chacha20-xor":
            from chacha20_xor_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "chacha20-block":
            from chacha20_block_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "poly1305-blocks":
            from poly1305_blocks_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "poly1305-init":
            from poly1305_init_evidence import fresh
            fresh(root, args.build, selected["expected_statement"], support, args.evidence)
        if proof.name == "bls-fp2-mul":
            fresh_bls_fp2_mul_replay(root, args.build, support)
        if proof.name == "bls-fp2-square":
            fresh_bls_fp2_square_replay(root, args.build, support)
        if proof.name == "bls-fp2-inverse":
            fresh_bls_fp2_inverse_replay(root, args.build, support)
        if proof.name == "p256-ecdh":
            fresh_p256_ecdh_replay(root, args.build, support)
        if proof.name == "p256-point-load":
            fresh_p256_point_load_replay(root, args.build, support)
        if proof.name == "bls-fp2-sqrt":
            fresh_bls_fp2_sqrt_replay(root, args.build, support)
        if proof.name == "bls-g1-add-affine":
            fresh_bls_g1_add_affine_replay(root, args.build, support)
        if proof.name == "bls-fp6-inverse":
            fresh_bls_fp6_inverse_replay(root, args.build, support)
        if proof.name == "bls-fp12-inverse":
            fresh_bls_fp12_inverse_replay(root, args.build, support)
        if proof.name == "bls-fp12-mul":
            fresh_bls_fp12_mul_replay(root, args.build, support)
        if proof.name == "bls-fp12-cyclotomic-square":
            fresh_bls_fp12_cyclotomic_square_replay(root, args.build, support)
        if proof.name == "bls-fp12-mul-line":
            fresh_bls_fp12_mul_line_replay(root, args.build, support)
        if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
            fresh_secp_modular(root, args.build, args.evidence, proof)
        if proof.name == "bls-final-exponentiation":
            fresh_bls_final_exponentiation_replay(root, args.build, support)
        if proof.name == "kzg-interpolate":
            fresh_kzg_interpolate_replay(root, args.build, support)
        if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
            fresh_kzg_compute_verify_cell_kzg_proof_batch_challenge_replay(root, args.build, support)
        if proof.name == "kzg-compute-challenge":
            fresh_kzg_compute_challenge_replay(root, args.build, support)
        if proof.name == "kzg-compute-blob-kzg-proof":
            fresh_kzg_compute_blob_kzg_proof_replay(root, args.build, support)
        if proof.name == "kzg-compute-kzg-proof":
            fresh_kzg_compute_kzg_proof_replay(root, args.build, support)
        if proof.name == "kzg-blob-to-kzg-commitment":
            fresh_kzg_blob_to_kzg_commitment_replay(root, args.build, support)
        if proof.name == "kzg-compute-cells-and-kzg-proofs":
            fresh_kzg_compute_cells_and_kzg_proofs_replay(root, args.build, support)
        if proof.name == "kzg-compute-cells":
            fresh_kzg_compute_cells_replay(root, args.build, support)
        if proof.name == "kzg-extended-cells":
            fresh_kzg_extended_cells_replay(root, args.build, support)
        if proof.name == "kzg-coset-fft":
            fresh_kzg_coset_fft_replay(root, args.build, support)
        if proof.name == "kzg-eval-to-coeff":
            fresh_kzg_eval_to_coeff_replay(root, args.build, support)
        if proof.name == "kzg-g1-lincomb":
            fresh_kzg_g1_lincomb_replay(root, args.build, support)
        if proof.name == "kzg-g1-fft":
            fresh_kzg_g1_fft_replay(root, args.build, support)
        if proof.name == "kzg-fft":
            fresh_kzg_fft_replay(root, args.build, support)
        if proof.name == "kzg-fk20":
            fresh_kzg_fk20_replay(root, args.build, support)
        if proof.name == "kzg-proof-impl":
            fresh_kzg_proof_impl_replay(root, args.build, support)
        if proof.name == "kzg-evaluate":
            fresh_kzg_evaluate_replay(root, args.build, support)
        if proof.name == "kzg-quotient-in-domain":
            fresh_kzg_quotient_in_domain_replay(root, args.build, support)
        if proof.name == "kzg-batch-inverse":
            fresh_kzg_batch_inverse_replay(root, args.build, support)
        if proof.name == "bls-key-cache-fill":
            fresh_bls_key_cache_fill_replay(root, args.build, support)
        if proof.name == "bls-eth-aggregate-pubkeys":
            fresh_bls_eth_aggregate_pubkeys_replay(root, args.build, support)
        if proof.name == "bls-aggregate-keys":
            fresh_bls_aggregate_keys_replay(root, args.build, support)
        if proof.name == "bls-sk-to-pk":
            fresh_bls_sk_to_pk_replay(root, args.build, support)
        if proof.name == "bls-iso-map-g2":
            fresh_bls_iso_map_g2_replay(root, args.build, support)
        if proof.name == "bls-swu-g":
            fresh_bls_swu_g_replay(root, args.build, support)
        if proof.name == "bls-fp12-cyclotomic-pow":
            fresh_bls_fp12_cyclotomic_pow_replay(root, args.build, support)
        if proof.name == "bls-fp12-frobenius":
            fresh_bls_fp12_frobenius_replay(root, args.build, support)
        if proof.name == "bls-fp12-square":
            fresh_bls_fp12_square_replay(root, args.build, support)
        if proof.name == "bls-fp6-mul":
            fresh_bls_fp6_mul_replay(root, args.build, support)
        if proof.name == "bls-g1-affine":
            fresh_bls_g1_affine_replay(root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name == "bls-g2-affine":
            fresh_bls_g2_affine_replay(root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name == "bls-g2-compress":
            fresh_bls_g2_compress_replay(root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name == "bls-psi2":
            fresh_bls_psi2_replay(root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name == "bls-psi":
            fresh_bls_psi_replay(root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
            fresh_bls_g2_group_replay(proof, root, args.build, selected["expected_statement"], args.evidence, support)
        if proof.name in {"sha512-update", "sha512-one-shot"}:
            fresh_sha512_stream_audit(root, selected["expected_statement"], proof, replay=True)
        if proof.name == "ed25519-expand":
            fresh_ed25519_expand_audit(root, selected["expected_statement"], replay=True)
        if proof.name == "ed25519-point-decode":
            from ed25519_point_decode_evidence import fresh_audit
            fresh_audit(root, selected["expected_statement"], proof.theorems, replay=True)
        if proof.name == "ed25519-sign":
            from ed25519_sign_evidence import fresh_audit
            fresh_audit(root, selected["expected_statement"], replay=True)
        if proof.name == "ed25519-verify":
            from ed25519_verify_evidence import fresh_audit
            fresh_audit(root, selected["expected_statement"], replay=True)
        if proof.name == "ed25519-hash":
            from ed25519_hash_evidence import fresh_audit
            fresh_audit(root, selected["expected_statement"], proof.theorems, replay=True)
        if proof.name == "ed25519-public-key":
            from ed25519_public_key_evidence import fresh_audit
            fresh_audit(root, selected["expected_statement"], proof.theorems, replay=True)
        result = checked_receipt(root, args.build, selected, args.trusted_sha256, support, proof, index)
        if result != json.loads((args.evidence / proof.receipt).read_text()):
            raise ValueError(f"{proof.name} receipt differs from the trusted validation")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(raw_json(result))
        if args.verified_replay_dir and replay_evidence.job_name(proof.name) in replay_evidence.RECIPES:
            try:
                identity, scope, scope_v2 = replay_keys(root, proof, args.build)
            except Ineligible as err:
                print(f"No replay record issued for {proof.name}: {err}")
            else:
                output = args.verified_replay_dir / f"{proof.name}.json"
                replay_evidence.issue(root, proof.name, identity, output, scope, scope_v2)
        return

    build = ROOT / "build"
    output = build / "verification"
    if isinstance(proof, KzgBatchProof):
        build = args.build or build
        output = args.evidence or build / "verification"
    if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-emit", "poly1305-blocks", "poly1305", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "p256-point-load", "p256-ecdh", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
        build = args.build or build
        output = args.evidence or build / "verification"
    output.mkdir(parents=True, exist_ok=True)
    if args.action == "prepare":
        review_name = proof.review_name or proof.name.split("-")[0]
        review = output / f"{review_name}-equal-review"
        review.mkdir(exist_ok=True)
        data = raw_json(manifest(ROOT, proof))
        (review / "manifest.json").write_bytes(data)
        (review / "Expected.lean").write_text(expected_statement(proof))
        print("Candidate manifest SHA-256: " + sha256(data))
    elif args.action == "report":
        (output / proof.support).write_bytes(raw_json(evidence(ROOT, build, output, proof)))
    else:
        receipt = output / proof.receipt
        receipt.unlink(missing_ok=True)
        if args.trusted_manifest is None or args.trusted_manifest.resolve().is_relative_to(ROOT):
            parser.error("the selected manifest must be supplied outside the candidate checkout")
        if not args.trusted_sha256:
            parser.error("the selected manifest digest is required")
        selected = validate_manifest(ROOT, args.trusted_manifest.read_bytes(), args.trusted_sha256, proof)
        if replay_path is not None:
            from check_lean_dependencies import check as check_dependencies
            # The approved replay identity includes the exact Lake package pins.
            # This runner reads only the vendored sources and current binaries.
            check_dependencies(ROOT, check_package_checkouts=False)
            if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp2-mul-fp", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "keccak-256", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
                raise ValueError(f"{proof.name} requires fresh kernel replay for this build")
            replay = json.loads(replay_path.read_bytes())
            index = json.loads((build / replay_evidence.BASELINE).read_bytes())
            identity, scope, scope_v2 = replay_keys(ROOT, proof, build)
            replay_evidence.verify(replay, proof.name, identity, index, scope, scope_v2)
            result = receipt_fields(ROOT, build, args.trusted_sha256, proof, replay)
            support = {**result, "axiom_audit": sorted(proof.theorems)}
            (output / proof.support).write_bytes(raw_json(support))
        else:
            identity = proof.name.replace("-", "_") if proof.module == "Curve25519Sub" else proof.module or proof.namespace
            expected = output / f"ExternallyPinnedExpected{identity}.lean"
            expected.write_text(selected["expected_statement"])
            lean_options = ["--tstack=400000"] if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "kzg-cell-indices", "bls-g1-in-subgroup", "bls-g1-decode", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "bls-g1-uncompress", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "bls-g1-compress", "bls-fp2-add", "bls-fp2-sub", "bls-fp2-mul-nr", "bls-fp2-mul-fp", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "kzg-shift-vals", "bls-fp2-neg", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"} else []
            if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"}:
                lean_options.append("--trust=0")
            if isinstance(proof, (Fp2CompatProof, KzgBatchProof)):
                lean_options = ["--tstack=400000"]
            subprocess.run(["lake", "env", "lean", *lean_options, expected], cwd=ROOT, check=True)
            support = json.loads((output / proof.support).read_text())
            if isinstance(proof, (Fp2CompatProof, KzgBatchProof)) and support != evidence(ROOT, build, output, proof):
                raise ValueError(f"{proof.name} supporting logs differ")
            if proof.name in {"secp256k1-mod-add", "secp256k1-mod-sub", "secp256k1-mod-mul", "secp256k1-mod-pow", "secp256k1-point-affine", "secp256k1-point-double", "secp256k1-point-add", "secp256k1-point-mul", "secp256k1-public-key", "secp256k1-lift-x", "secp256k1-decompress", "secp256k1-ecdh", "chacha20-aead-decrypt", "chacha20-aead-encrypt", "chacha20-xor", "chacha20-block", "poly1305-blocks", "poly1305", "poly1305-emit", "poly1305-init", "kzg-cell-indices", "bls-fp6-add", "bls-fp6-sub", "bls-fp6-mul-v", "bls-fp2-square", "bls-fp2-mul", "bls-fp2-inverse", "bls-fp2-sqrt", "bls-g1-add-affine", "bls-fp6-inverse", "bls-fp12-inverse", "bls-fp12-mul", "bls-fp12-cyclotomic-square", "bls-fp12-mul-line", "bls-final-exponentiation", "kzg-interpolate", "kzg-compute-verify-cell-kzg-proof-batch-challenge", "kzg-compute-challenge", "kzg-compute-blob-kzg-proof", "kzg-compute-kzg-proof", "kzg-blob-to-kzg-commitment", "kzg-compute-cells-and-kzg-proofs", "kzg-compute-cells", "kzg-extended-cells", "kzg-coset-fft", "kzg-eval-to-coeff", "kzg-g1-lincomb", "kzg-g1-fft", "kzg-fft", "kzg-fk20", "kzg-proof-impl", "kzg-evaluate", "kzg-quotient-in-domain", "kzg-batch-inverse", "bls-key-cache-fill", "bls-eth-aggregate-pubkeys", "bls-aggregate-keys", "bls-sk-to-pk", "bls-iso-map-g2", "bls-swu-g", "bls-fp12-cyclotomic-pow", "bls-fp12-frobenius", "bls-fp12-square", "bls-fp6-mul", "p256-ecdh", "p256-point-load", "bls-g1-affine", "bls-g2-affine", "bls-g2-compress", "bls-psi2", "bls-psi", "bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode", "kzg-shift-vals", "bls-fp2-mul-fp", "kzg-validate-g1", "bls-key-validate-point", "bls-key-validate", "p256-mod-pow", "p256-mod-add", "p256-mod-sub", "p256-mod-mul", "p256-point-double", "p256-point-add", "p256-point-affine", "p256-point-mul", "p256-public-key", "secp256k1-sign", "secp256k1-verify", "p256-sign", "p256-verify"} and support != json.loads(raw_json(evidence(ROOT, build, output, proof))):
                raise ValueError(f"{proof.name} supporting evidence differs from its audit, kernel and native logs")
            if proof.name in {"keccak-256", "sha512-init", "kzg-fr-add", "kzg-fr-sub", "kzg-fr-mul", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge", "sha512-blocks", "sha512-final", "sha512-update", "sha512-one-shot", "ed25519-expand", "x25519-add", "x25519-sub", "x25519-mul-a24", "x25519-mul", "x25519-invert", "x25519", "x25519-cswap", "ed25519-point-add", "ed25519-point-mul", "ed25519-point-decode", "ed25519-public-key", "ed25519-hash", "ed25519-sign", "ed25519-verify"} and support != evidence(ROOT, build, output, proof):
                raise ValueError(f"{proof.name} supporting evidence differs from the audit and replay logs")
            if proof.name in {"kzg-cell-indices", "kzg-fr-canonical", "kzg-fr-to-bytes", "kzg-fr-from-bytes", "kzg-fr-from-u64", "kzg-fr-from-digest", "kzg-fr-pow", "kzg-fr-inverse", "kzg-roots-of-unity", "kzg-blob-to-poly", "kzg-bit-reversal", "kzg-domain", "kzg-challenge", "kzg-cell-challenge"}:
                fresh_kzg_scalar_replay(ROOT, build, selected["expected_statement"], support, proof, output)
            if proof.name == "kzg-shift-vals":
                fresh_kzg_shift_vals_replay(ROOT, build, selected["expected_statement"], support, replay_native=False)
            if proof.name == "poly1305-emit":
                from poly1305_emit_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "poly1305":
                from poly1305_mac_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)

            if proof.name == "chacha20-aead-encrypt":
                from chacha20_aead_encrypt_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "chacha20-aead-decrypt":
                from chacha20_aead_decrypt_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "chacha20-xor":
                from chacha20_xor_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "chacha20-block":
                from chacha20_block_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "poly1305-blocks":
                from poly1305_blocks_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "poly1305-init":
                from poly1305_init_evidence import fresh
                fresh(ROOT, build, selected["expected_statement"], support, output)
            if proof.name == "bls-fp2-mul":
                fresh_bls_fp2_mul_replay(ROOT, build, support)
            if proof.name == "bls-fp2-square":
                fresh_bls_fp2_square_replay(ROOT, build, support)
            if proof.name == "bls-fp2-inverse":
                fresh_bls_fp2_inverse_replay(ROOT, build, support)
            if proof.name == "p256-ecdh":
                fresh_p256_ecdh_replay(ROOT, build, support)
            if proof.name == "p256-point-load":
                fresh_p256_point_load_replay(ROOT, build, support)
            if proof.name == "bls-fp2-sqrt":
                fresh_bls_fp2_sqrt_replay(ROOT, build, support)
            if proof.name == "bls-g1-add-affine":
                fresh_bls_g1_add_affine_replay(ROOT, build, support)
            if proof.name == "bls-fp6-inverse":
                fresh_bls_fp6_inverse_replay(ROOT, build, support)
            if proof.name == "bls-fp12-inverse":
                fresh_bls_fp12_inverse_replay(ROOT, build, support)
            if proof.name == "bls-fp12-mul":
                fresh_bls_fp12_mul_replay(ROOT, build, support)
            if proof.name == "bls-fp12-cyclotomic-square":
                fresh_bls_fp12_cyclotomic_square_replay(ROOT, build, support)
            if proof.name == "bls-fp12-mul-line":
                fresh_bls_fp12_mul_line_replay(ROOT, build, support)
            if proof.name == "bls-final-exponentiation":
                fresh_bls_final_exponentiation_replay(ROOT, build, support, replay=False)
            if proof.name == "kzg-interpolate":
                fresh_kzg_interpolate_replay(ROOT, build, support)
            if proof.name == "kzg-compute-verify-cell-kzg-proof-batch-challenge":
                fresh_kzg_compute_verify_cell_kzg_proof_batch_challenge_replay(ROOT, build, support)
            if proof.name == "kzg-compute-challenge":
                fresh_kzg_compute_challenge_replay(ROOT, build, support)
            if proof.name == "kzg-compute-blob-kzg-proof":
                fresh_kzg_compute_blob_kzg_proof_replay(ROOT, build, support)
            if proof.name == "kzg-compute-kzg-proof":
                fresh_kzg_compute_kzg_proof_replay(ROOT, build, support)
            if proof.name == "kzg-blob-to-kzg-commitment":
                fresh_kzg_blob_to_kzg_commitment_replay(ROOT, build, support)
            if proof.name == "kzg-compute-cells-and-kzg-proofs":
                fresh_kzg_compute_cells_and_kzg_proofs_replay(ROOT, build, support, replay=False)
            if proof.name == "kzg-compute-cells":
                fresh_kzg_compute_cells_replay(ROOT, build, support)
            if proof.name == "kzg-extended-cells":
                fresh_kzg_extended_cells_replay(ROOT, build, support)
            if proof.name == "kzg-coset-fft":
                fresh_kzg_coset_fft_replay(ROOT, build, support)
            if proof.name == "kzg-eval-to-coeff":
                fresh_kzg_eval_to_coeff_replay(ROOT, build, support)
            if proof.name == "kzg-g1-lincomb":
                fresh_kzg_g1_lincomb_replay(ROOT, build, support)
            if proof.name == "kzg-g1-fft":
                fresh_kzg_g1_fft_replay(ROOT, build, support)
            if proof.name == "kzg-fft":
                fresh_kzg_fft_replay(ROOT, build, support)
            if proof.name == "kzg-fk20":
                fresh_kzg_fk20_replay(ROOT, build, support, replay=False)
            if proof.name == "kzg-proof-impl":
                fresh_kzg_proof_impl_replay(ROOT, build, support)
            if proof.name == "kzg-evaluate":
                fresh_kzg_evaluate_replay(ROOT, build, support)
            if proof.name == "kzg-quotient-in-domain":
                fresh_kzg_quotient_in_domain_replay(ROOT, build, support)
            if proof.name == "kzg-batch-inverse":
                fresh_kzg_batch_inverse_replay(ROOT, build, support)
            if proof.name == "bls-key-cache-fill":
                fresh_bls_key_cache_fill_replay(ROOT, build, support)
            if proof.name == "bls-eth-aggregate-pubkeys":
                fresh_bls_eth_aggregate_pubkeys_replay(ROOT, build, support)
            if proof.name == "bls-aggregate-keys":
                fresh_bls_aggregate_keys_replay(ROOT, build, support)
            if proof.name == "bls-sk-to-pk":
                fresh_bls_sk_to_pk_replay(ROOT, build, support)
            if proof.name == "bls-iso-map-g2":
                fresh_bls_iso_map_g2_replay(ROOT, build, support)
            if proof.name == "bls-swu-g":
                fresh_bls_swu_g_replay(ROOT, build, support)
            if proof.name == "bls-fp12-cyclotomic-pow":
                fresh_bls_fp12_cyclotomic_pow_replay(ROOT, build, support)
            if proof.name == "bls-fp12-frobenius":
                fresh_bls_fp12_frobenius_replay(ROOT, build, support)
            if proof.name == "bls-fp12-square":
                fresh_bls_fp12_square_replay(ROOT, build, support, replay=False)
            if proof.name == "bls-fp6-mul":
                fresh_bls_fp6_mul_replay(ROOT, build, support)
            if proof.name == "bls-g1-affine":
                fresh_bls_g1_affine_replay(ROOT, build, selected["expected_statement"], output, support)
            if proof.name == "bls-g2-affine":
                fresh_bls_g2_affine_replay(ROOT, build, selected["expected_statement"], output, support)
            if proof.name == "bls-g2-compress":
                fresh_bls_g2_compress_replay(ROOT, build, selected["expected_statement"], output, support)
            if proof.name == "bls-psi2":
                fresh_bls_psi2_replay(ROOT, build, selected["expected_statement"], output, support)
            if proof.name == "bls-psi":
                fresh_bls_psi_replay(ROOT, build, selected["expected_statement"], output, support)
            if proof.name in {"bls-g2-double", "bls-g2-add", "bls-miller-double", "bls-miller-add", "bls-fast-verify", "kzg-verify-blob-kzg-proof", "kzg-verify-kzg-proof", "kzg-verify-impl", "kzg-trusted-setup-of-bytes", "bls-eth-fast-aggregate-verify", "bls-fast-aggregate-verify-cached", "bls-fast-aggregate-verify", "bls-verify", "bls-core-verify", "bls-core-verify-point", "bls-pairing-check", "bls-miller-loop", "bls-sign", "bls-hash-to-g2", "bls-hash-to-g2-point", "bls-simple-swu", "bls-aggregate", "bls-xmd", "bls-expand-message-xmd", "bls-g2-mul", "bls-g2-mul-neg-x", "bls-clear-cofactor", "bls-g2-in-subgroup", "bls-g2-uncompress", "bls-g2-decode"}:
                fresh_bls_g2_group_replay(proof, ROOT, build, selected["expected_statement"], output, support, replay=False)
            if proof.name in {"sha512-update", "sha512-one-shot"}:
                fresh_sha512_stream_audit(ROOT, selected["expected_statement"], proof, replay=False)
            if proof.name == "ed25519-expand":
                fresh_ed25519_expand_audit(ROOT, selected["expected_statement"], replay=False)
            if proof.name == "ed25519-point-decode":
                from ed25519_point_decode_evidence import fresh_audit
                fresh_audit(ROOT, selected["expected_statement"], proof.theorems, replay=False)
            if proof.name == "ed25519-sign":
                from ed25519_sign_evidence import fresh_audit
                fresh_audit(ROOT, selected["expected_statement"], replay=False)
            if proof.name == "ed25519-verify":
                from ed25519_verify_evidence import fresh_audit
                fresh_audit(ROOT, selected["expected_statement"], replay=False)
            if proof.name == "ed25519-hash":
                from ed25519_hash_evidence import fresh_audit
                fresh_audit(ROOT, selected["expected_statement"], proof.theorems, replay=False)
            if proof.name == "ed25519-public-key":
                from ed25519_public_key_evidence import fresh_audit
                fresh_audit(ROOT, selected["expected_statement"], proof.theorems, replay=False)
            result = checked_receipt(ROOT, build, selected, args.trusted_sha256, support, proof)
        receipt.write_bytes(raw_json(result))


if __name__ == "__main__":
    main()

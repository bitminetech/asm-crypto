"""Reuse Lean checks attested by the protected external-verification workflow."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proof_replay_inputs import Ineligible, source_identity


WORKFLOW = "arm64-equal-pin.yml"
INDEX = "verified-lean-replays"
BASELINE = "lean-replay-index.json"
VECTOR_HASHES = "lean-vector-inputs.json"
VECTOR_FILES = {
    "ed25519-public-key": ("ed25519-rfc8032.bin", "ed25519-generated.bin"),
    "sha512-one-shot": ("sha512-cavp.bin", "sha512-generated.bin"),
    "ctr": ("aes-kat.bin", "aes-ctr-generated.bin"),
    "x25519": ("x25519-rfc.bin", "x25519-wycheproof.bin", "x25519-generated.bin"),
}
RECIPES = {
    "aes128-gcm-ae": (
        "Proofs.AES128GCMAEEqual",
        "tests/runner/lean/AES128GCMAEVectors.lean",
        "tests/runner/lean/CheckAES128GCMAE.lean",
    ),
    "aes128-gcm-ad": (
        "Proofs.AES128GCMADEqual",
        "tests/runner/lean/AES128GCMADVectors.lean",
        "tests/runner/lean/CheckAES128GCMAD.lean",
    ),
    "ed25519-scalar-mul": (
        "Proofs.Ed25519ScalarMulEqual",
        "tests/runner/lean/Ed25519ScalarMulVectors.lean",
        "tests/runner/lean/CheckEd25519ScalarMul.lean",
    ),
    "ed25519-scalar-reduce": (
        "Proofs.Ed25519ScalarReduceEqual",
        "tests/runner/lean/Ed25519ScalarReduceVectors.lean",
        "tests/runner/lean/CheckEd25519ScalarReduce.lean",
    ),
    "ed25519-point-encode": (
        "Proofs.Ed25519PointEncode.AllEqual",
        "tests/runner/lean/ExpectedEd25519PointEncode.lean",
        "tests/runner/lean/CheckEd25519PointEncodeEqual.lean",
    ),
    "ed25519-point-double": (
        "Proofs.Ed25519PointDouble.AllEqual",
        "tests/runner/lean/ExpectedEd25519PointDouble.lean",
        "tests/runner/lean/CheckEd25519PointDoubleEqual.lean",
    ),
    "ed25519-point-add": (
        "Proofs.Ed25519PointAdd.AllEqual",
        "tests/runner/lean/ExpectedEd25519PointAdd.lean",
        "tests/runner/lean/CheckEd25519PointAddEqual.lean",
    ),
    "ed25519-point-mul": (
        "Proofs.Ed25519PointMul.AllEqual",
        "tests/runner/lean/ExpectedEd25519PointMul.lean",
        "tests/runner/lean/CheckEd25519PointMulEqual.lean",
    ),
    "ed25519-fe-pow": (
        "Proofs.Ed25519FePow.AllEqual",
        "tests/runner/lean/Ed25519FePowVectors.lean",
        "tests/runner/lean/CheckEd25519FePow.lean",
    ),
    "ed25519-public-key": (
        "Proofs.Ed25519PublicKey.AllEqual",
        "tests/runner/lean/Ed25519PublicKeyVectors.lean",
        "tests/runner/lean/CheckEd25519PublicKey.lean",
    ),
    "sha512-blocks": (
        "Proofs.SHA512Blocks.AllEqual",
        "tests/runner/generate_sha512_block_vectors.py",
        "tests/runner/lean/SHA512BlocksVectors.lean",
        "tests/runner/lean/CheckSHA512Blocks.lean",
    ),
    "sha512-final": (
        "Proofs.SHA512Final.AllEqual",
        "tests/runner/generate_sha512_final_vectors.py",
        "tests/runner/lean/SHA512FinalVectors.lean",
        "tests/runner/lean/CheckSHA512Final.lean",
    ),
    "sha512-one-shot": (
        "Proofs.SHA512OneShot.AllEqual",
        "tests/runner/lean/SHA512DigestVectors.lean",
        "tests/runner/lean/CheckSHA512OneShot.lean",
    ),
    "ctr": (
        "Proofs.AES128Core",
        "tests/runner/lean/AES128CTRVectors.lean",
        "tests/runner/lean/AES128BitsliceVectors.lean",
        "tests/runner/lean/AES128MixVectors.lean",
        "tests/runner/lean/AES128SboxVectors.lean",
        "tests/runner/lean/CheckAES128CTR.lean",
        "tests/runner/lean/CheckAES128Core.lean",
    ),
    "x25519": (
        "Proofs.X25519.AllEqual",
        "tests/runner/lean/X25519Vectors.lean",
        "tests/runner/lean/CheckX25519.lean",
    ),
    "bls-fp-add": (
        "Proofs.BlsFpAddEqual",
        "tests/runner/lean/BlsFpAddVectors.lean",
        "tests/runner/lean/CheckBlsFpAdd.lean",
    ),
    "bls-fp-canonical": (
        "Proofs.BlsFpCanonicalEqual",
        "tests/runner/lean/BlsFpCanonicalVectors.lean",
        "tests/runner/lean/CheckBlsFpCanonical.lean",
    ),
    "bls-fp-from-bytes": (
        "Proofs.BlsFpFromBytesEqual",
        "tests/runner/lean/BlsFpFromBytesVectors.lean",
        "tests/runner/lean/CheckBlsFpFromBytes.lean",
    ),
    "bls-fp-from-bytes64": (
        "Proofs.BlsFpFromBytes64Equal",
        "tests/runner/lean/BlsFpFromBytes64Vectors.lean",
        "tests/runner/lean/CheckBlsFpFromBytes64.lean",
    ),
    "bls-fp-mul": (
        "Proofs.BlsFpMulEqual",
        "tests/runner/lean/BlsFpMulVectors.lean",
        "tests/runner/lean/CheckBlsFpMul.lean",
    ),
    "bls-fp-neg": (
        "Proofs.BlsFpNegEqual",
        "tests/runner/lean/BlsFpNegVectors.lean",
        "tests/runner/lean/CheckBlsFpNeg.lean",
    ),
    "bls-fp-add-standard": (
        "Proofs.BlsFpAddStandardEqual",
        "tests/runner/lean/ExpectedBlsFpAddStandardAmbient.lean",
        "tests/runner/lean/BlsFpAddVectors.lean",
        "tests/runner/lean/CheckBlsFpAddStandardAmbient.lean",
    ),
    "bls-fp-mul-standard": (
        "Proofs.BlsFpMulStandardEqual",
        "tests/runner/lean/ExpectedBlsFpMulStandardAmbient.lean",
        "tests/runner/lean/BlsFpMulVectors.lean",
        "tests/runner/lean/CheckBlsFpMulStandardAmbient.lean",
    ),
    "bls-fp-sub-standard": (
        "Proofs.BlsFpSubStandardEqual",
        "tests/runner/lean/ExpectedBlsFpSubStandardAmbient.lean",
        "tests/runner/lean/BlsFpSubVectors.lean",
        "tests/runner/lean/CheckBlsFpSubStandard.lean",
    ),
    "bls-fp-pow": (
        "Proofs.BlsFpPowStandardEqual",
        "tests/runner/lean/BlsFpPowVectors.lean",
        "tests/runner/lean/CheckBlsFpPowStandard.lean",
    ),
    "bls-fp-inverse": (
        "Proofs.BlsFpInverseStandardEqual",
        "tests/runner/lean/ExpectedBlsFpInverseStandard.lean",
        "tests/runner/lean/BlsFpInverseVectors.lean",
        "tests/runner/lean/CheckBlsFpInverse.lean",
    ),
    "bls-fp2-inverse": (
        "Proofs.BlsFp2InverseEqual",
        "tests/runner/lean/ExpectedBlsFp2Inverse.lean",
        "tests/runner/lean/BlsFp2InverseVectors.lean",
        "tests/runner/lean/CheckBlsFp2Inverse.lean",
    ),
    "bls-g1-affine": (
        "Proofs.BlsG1AffineEqual",
        "tests/runner/lean/ExpectedBlsG1AffineStandard.lean",
        "tests/runner/lean/BlsG1AffineVectors.lean",
        "tests/runner/lean/CheckBlsG1Affine.lean",
    ),
    "bls-g1-compress": (
        "Proofs.BlsG1CompressEqual",
        "tests/runner/lean/ExpectedBlsG1CompressStandard.lean",
        "tests/runner/lean/BlsG1CompressVectors.lean",
        "tests/runner/lean/CheckBlsG1Compress.lean",
    ),
    "bls-g2-compress": (
        "Proofs.BlsG2CompressEqual",
        "tests/runner/lean/BlsG2CompressVectors.lean",
        "tests/runner/lean/CheckBlsG2Compress.lean",
    ),
    "bls-g2-affine": (
        "Proofs.BlsG2AffineEqual",
        "tests/runner/lean/ExpectedBlsG2AffineStandard.lean",
        "tests/runner/lean/BlsG2AffineVectors.lean",
        "tests/runner/lean/CheckBlsG2Affine.lean",
    ),
    "bls-psi2": (
        "Proofs.BlsPsi2Equal",
        "tests/runner/lean/ExpectedBlsPsi2Standard.lean",
        "tests/runner/lean/BlsPsi2Vectors.lean",
        "tests/runner/lean/CheckBlsPsi2.lean",
    ),
    "bls-psi": (
        "Proofs.BlsPsiEqual",
        "tests/runner/lean/ExpectedBlsPsiStandard.lean",
        "tests/runner/lean/BlsPsiVectors.lean",
        "tests/runner/lean/CheckBlsPsi.lean",
    ),
    "bls-fp6-inverse": (
        "Proofs.BlsFp6InverseEqual",
        "tests/runner/lean/ExpectedBlsFp6Inverse.lean",
        "tests/runner/lean/BlsFp6InverseVectors.lean",
        "tests/runner/lean/CheckBlsFp6Inverse.lean",
    ),
    "bls-fp12-inverse": (
        "Proofs.BlsFp12InverseEqual",
        "tests/runner/lean/ExpectedBlsFp12Inverse.lean",
        "tests/runner/lean/BlsFp12InverseVectors.lean",
        "tests/runner/lean/CheckBlsFp12Inverse.lean",
    ),
    "bls-fp2-sqrt": (
        "Proofs.BlsFp2SqrtEqual",
        "tests/runner/lean/ExpectedBlsFp2Sqrt.lean",
        "tests/runner/lean/BlsFp2SqrtVectors.lean",
        "tests/runner/lean/CheckBlsFp2Sqrt.lean",
    ),
    "bls-fp-sign-bit": (
        "Proofs.BlsFpSignBitEqual",
        "tests/runner/lean/BlsFpSignBitVectors.lean",
        "tests/runner/lean/CheckBlsFpSignBit.lean",
    ),
    "bls-fp-sqrt": (
        "Proofs.BlsFpSqrtEqual",
        "tests/runner/lean/ExpectedBlsFpSqrtStandard.lean",
        "tests/runner/lean/BlsFpSqrtVectors.lean",
        "tests/runner/lean/CheckBlsFpSqrt.lean",
    ),
    "bls-fp-sub": (
        "Proofs.BlsFpSubEqual",
        "tests/runner/lean/BlsFpSubVectors.lean",
        "tests/runner/lean/CheckBlsFpSub.lean",
    ),
    "bls-fp-to-bytes": (
        "Proofs.BlsFpToBytesEqual",
        "tests/runner/lean/BlsFpToBytesVectors.lean",
        "tests/runner/lean/CheckBlsFpToBytes.lean",
    ),
    "bls-fp12-conjugate": (
        "Proofs.BlsFp12ConjugateEqual",
        "tests/runner/lean/BlsFp12ConjugateVectors.lean",
        "tests/runner/lean/CheckBlsFp12Conjugate.lean",
    ),
    "bls-final-exponentiation": (
        "Proofs.BlsFinalExponentiationEqual",
        "tests/runner/lean/ExpectedBlsFinalExponentiation.lean",
        "tests/runner/lean/BlsFinalExponentiationVectors.lean",
        "tests/runner/lean/CheckBlsFinalExponentiation.lean",
    ),
    "kzg-interpolate": (
        "Proofs.KzgInterpolateEqual",
        "tests/runner/lean/ExpectedKzgInterpolate.lean",
        "tests/runner/lean/KzgInterpolateVectors.lean",
        "tests/runner/lean/CheckKzgInterpolate.lean",
    ),
    "kzg-compute-verify-cell-kzg-proof-batch-challenge": (
        "Proofs.KzgComputeVerifyCellKzgProofBatchChallengeEqual",
        "tests/runner/lean/ExpectedKzgComputeVerifyCellKzgProofBatchChallenge.lean",
        "tests/runner/lean/KzgComputeVerifyCellKzgProofBatchChallengeVectors.lean",
        "tests/runner/lean/CheckKzgComputeVerifyCellKzgProofBatchChallenge.lean",
    ),
    "kzg-compute-challenge": (
        "Proofs.KzgComputeChallengeEqual",
        "tests/runner/lean/ExpectedKzgComputeChallenge.lean",
        "tests/runner/lean/KzgComputeChallengeVectors.lean",
        "tests/runner/lean/CheckKzgComputeChallenge.lean",
    ),
    "kzg-compute-blob-kzg-proof": (
        "Proofs.KzgComputeBlobKzgProofEqual",
        "tests/runner/lean/ExpectedKzgComputeBlobKzgProof.lean",
        "tests/runner/lean/KzgComputeBlobKzgProofVectors.lean",
        "tests/runner/lean/CheckKzgComputeBlobKzgProof.lean",
    ),
    "kzg-compute-kzg-proof": (
        "Proofs.KzgComputeKzgProofEqual",
        "tests/runner/lean/ExpectedKzgComputeKzgProof.lean",
        "tests/runner/lean/KzgComputeKzgProofVectors.lean",
        "tests/runner/lean/CheckKzgComputeKzgProof.lean",
    ),
    "kzg-blob-to-kzg-commitment": (
        "Proofs.KzgBlobToKzgCommitmentEqual",
        "tests/runner/lean/ExpectedKzgBlobToKzgCommitment.lean",
        "tests/runner/lean/KzgBlobToKzgCommitmentVectors.lean",
        "tests/runner/lean/CheckKzgBlobToKzgCommitment.lean",
    ),
    "kzg-compute-cells-and-kzg-proofs": (
        "Proofs.KzgComputeCellsAndKzgProofsEqual",
        "tests/runner/lean/ExpectedKzgComputeCellsAndKzgProofs.lean",
        "tests/runner/lean/KzgComputeCellsAndKzgProofsVectors.lean",
        "tests/runner/lean/CheckKzgComputeCellsAndKzgProofs.lean",
    ),
    "kzg-compute-cells": (
        "Proofs.KzgComputeCellsEqual",
        "tests/runner/lean/ExpectedKzgComputeCells.lean",
        "tests/runner/lean/KzgComputeCellsVectors.lean",
        "tests/runner/lean/CheckKzgComputeCells.lean",
    ),
    "kzg-extended-cells": (
        "Proofs.KzgExtendedCellsEqual",
        "tests/runner/lean/ExpectedKzgExtendedCells.lean",
        "tests/runner/lean/KzgExtendedCellsVectors.lean",
        "tests/runner/lean/CheckKzgExtendedCells.lean",
    ),
    "kzg-coset-fft": (
        "Proofs.KzgCosetFftEqual",
        "tests/runner/lean/ExpectedKzgCosetFft.lean",
        "tests/runner/lean/KzgCosetFftVectors.lean",
        "tests/runner/lean/CheckKzgCosetFft.lean",
    ),
    "kzg-eval-to-coeff": (
        "Proofs.KzgEvalToCoeffEqual",
        "tests/runner/lean/ExpectedKzgEvalToCoeff.lean",
        "tests/runner/lean/KzgEvalToCoeffVectors.lean",
        "tests/runner/lean/CheckKzgEvalToCoeff.lean",
    ),
    "kzg-g1-lincomb": (
        "Proofs.KzgG1LincombEqual",
        "tests/runner/lean/ExpectedKzgG1Lincomb.lean",
        "tests/runner/lean/KzgG1LincombVectors.lean",
        "tests/runner/lean/CheckKzgG1Lincomb.lean",
    ),
    "kzg-g1-fft": (
        "Proofs.KzgG1FftEqual",
        "tests/runner/lean/ExpectedKzgG1Fft.lean",
        "tests/runner/lean/KzgG1FftVectors.lean",
        "tests/runner/lean/CheckKzgG1Fft.lean",
    ),
    "kzg-fft": (
        "Proofs.KzgFftEqual",
        "tests/runner/lean/ExpectedKzgFft.lean",
        "tests/runner/lean/KzgFftVectors.lean",
        "tests/runner/lean/CheckKzgFft.lean",
    ),
    "kzg-fk20": (
        "Proofs.KzgFk20Equal",
        "tests/runner/lean/ExpectedKzgFk20.lean",
        "tests/runner/lean/KzgFk20Vectors.lean",
        "tests/runner/lean/CheckKzgFk20.lean",
    ),
    "kzg-proof-impl": (
        "Proofs.KzgProofImplEqual",
        "tests/runner/lean/ExpectedKzgProofImpl.lean",
        "tests/runner/lean/KzgProofImplVectors.lean",
        "tests/runner/lean/CheckKzgProofImpl.lean",
    ),
    "kzg-evaluate": (
        "Proofs.KzgEvaluateEqual",
        "tests/runner/lean/ExpectedKzgEvaluate.lean",
        "tests/runner/lean/KzgEvaluateVectors.lean",
        "tests/runner/lean/CheckKzgEvaluate.lean",
    ),
    "kzg-quotient-in-domain": (
        "Proofs.KzgQuotientInDomainEqual",
        "tests/runner/lean/ExpectedKzgQuotientInDomain.lean",
        "tests/runner/lean/KzgQuotientInDomainVectors.lean",
        "tests/runner/lean/CheckKzgQuotientInDomain.lean",
    ),
    "kzg-batch-inverse": (
        "Proofs.KzgBatchInverseEqual",
        "tests/runner/lean/ExpectedKzgBatchInverse.lean",
        "tests/runner/lean/KzgBatchInverseVectors.lean",
        "tests/runner/lean/CheckKzgBatchInverse.lean",
    ),
    "bls-key-cache-fill": (
        "Proofs.BlsKeyCacheFillEqual",
        "tests/runner/lean/ExpectedBlsKeyCacheFill.lean",
        "tests/runner/lean/BlsKeyCacheFillVectors.lean",
        "tests/runner/lean/CheckBlsKeyCacheFill.lean",
    ),
    "bls-eth-aggregate-pubkeys": (
        "Proofs.BlsEthAggregatePubkeysEqual",
        "tests/runner/lean/ExpectedBlsEthAggregatePubkeys.lean",
        "tests/runner/lean/BlsEthAggregatePubkeysVectors.lean",
        "tests/runner/lean/CheckBlsEthAggregatePubkeys.lean",
    ),
    "bls-aggregate-keys": (
        "Proofs.BlsAggregateKeysEqual",
        "tests/runner/lean/ExpectedBlsAggregateKeys.lean",
        "tests/runner/lean/BlsAggregateKeysVectors.lean",
        "tests/runner/lean/CheckBlsAggregateKeys.lean",
    ),
    "bls-sk-to-pk": (
        "Proofs.BlsSkToPkEqual",
        "tests/runner/lean/ExpectedBlsSkToPk.lean",
        "tests/runner/lean/BlsSkToPkVectors.lean",
        "tests/runner/lean/CheckBlsSkToPk.lean",
    ),
    "bls-iso-map-g2": (
        "Proofs.BlsIsoMapG2Equal",
        "tests/runner/lean/ExpectedBlsIsoMapG2.lean",
        "tests/runner/lean/BlsIsoMapG2Vectors.lean",
        "tests/runner/lean/CheckBlsIsoMapG2.lean",
    ),
    "bls-swu-g": (
        "Proofs.BlsSwuGEqual",
        "tests/runner/lean/ExpectedBlsSwuG.lean",
        "tests/runner/lean/BlsSwuGVectors.lean",
        "tests/runner/lean/CheckBlsSwuG.lean",
    ),
    "bls-fp12-cyclotomic-pow": (
        "Proofs.BlsFp12CyclotomicPowEqual",
        "tests/runner/lean/ExpectedBlsFp12CyclotomicPow.lean",
        "tests/runner/lean/BlsFp12CyclotomicPowVectors.lean",
        "tests/runner/lean/CheckBlsFp12CyclotomicPow.lean",
    ),
    "bls-fp12-cyclotomic-square": (
        "Proofs.BlsFp12CyclotomicSquareStandardEqual",
        "tests/runner/lean/ExpectedBlsFp12CyclotomicSquareStandard.lean",
        "tests/runner/lean/BlsFp12CyclotomicSquareVectors.lean",
        "tests/runner/lean/CheckBlsFp12CyclotomicSquare.lean",
    ),
    "bls-fp12-frobenius": (
        "Proofs.BlsFp12FrobeniusEqual",
        "tests/runner/lean/ExpectedBlsFp12Frobenius.lean",
        "tests/runner/lean/BlsFp12FrobeniusVectors.lean",
        "tests/runner/lean/CheckBlsFp12Frobenius.lean",
    ),
    "bls-fp12-mul": (
        "Proofs.BlsFp12MulEqual",
        "tests/runner/lean/ExpectedBlsFp12MulStandard.lean",
        "tests/runner/lean/BlsFp12MulVectors.lean",
        "tests/runner/lean/CheckBlsFp12Mul.lean",
    ),
    "bls-fp12-mul-line": (
        "Proofs.BlsFp12MulLineStandardEqual",
        "tests/runner/lean/ExpectedBlsFp12MulLineStandard.lean",
        "tests/runner/lean/BlsFp12MulLineVectors.lean",
        "tests/runner/lean/CheckBlsFp12MulLine.lean",
    ),
    "bls-fp12-square": (
        "Proofs.BlsFp12SquareEqual",
        "tests/runner/lean/ExpectedBlsFp12Square.lean",
        "tests/runner/lean/BlsFp12SquareVectors.lean",
        "tests/runner/lean/CheckBlsFp12Square.lean",
    ),
    "bls-fp2-add": (
        "Proofs.BlsFp2AddStandardEqual",
        "tests/runner/lean/BlsFp2AddVectors.lean",
        "tests/runner/lean/CheckBlsFp2Add.lean",
        "tests/runner/lean/ExpectedBlsFp2AddStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
    ),
    "bls-fp2-mul": (
        "Proofs.BlsFp2MulEqual",
        "tests/runner/lean/BlsFp2MulVectors.lean",
        "tests/runner/lean/CheckBlsFp2Mul.lean",
    ),
    "bls-fp2-mul-fp": (
        "Proofs.BlsFp2MulFpStandardEqual",
        "tests/runner/lean/BlsFp2MulFpVectors.lean",
        "tests/runner/lean/CheckBlsFp2MulFp.lean",
        "tests/runner/lean/ExpectedBlsFp2MulFpStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
        "tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py",
    ),
    "bls-fp2-mul-nr": (
        "Proofs.BlsFp2MulNrStandardEqual",
        "tests/runner/lean/BlsFp2MulNrVectors.lean",
        "tests/runner/lean/CheckBlsFp2MulNr.lean",
        "tests/runner/lean/ExpectedBlsFp2MulNrStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
    ),
    "bls-fp2-neg": (
        "Proofs.BlsFp2NegEqual",
        "tests/runner/lean/BlsFp2NegVectors.lean",
        "tests/runner/lean/CheckBlsFp2Neg.lean",
    ),
    "bls-fp2-sgn0": (
        "Proofs.BlsFp2Sgn0Equal",
        "tests/runner/lean/BlsFp2Sgn0Vectors.lean",
        "tests/runner/lean/CheckBlsFp2Sgn0.lean",
        "tests/runner/generate_bls_fp2_sgn0_sail.py",
        "tests/runner/generate_riscv64_sail_decode.py",
        "tests/runner/lean/ExpectedBlsFp2Sgn0.lean",
    ),
    "bls-fp2-sign-bit": (
        "Proofs.BlsFp2SignBitEqual",
        "tests/runner/lean/BlsFp2SignBitVectors.lean",
        "tests/runner/lean/CheckBlsFp2SignBit.lean",
    ),
    "bls-fp2-square": (
        "Proofs.BlsFp2SquareStandardEqual",
        "tests/runner/lean/BlsFp2SquareVectors.lean",
        "tests/runner/lean/CheckBlsFp2Square.lean",
        "tests/runner/lean/ExpectedBlsFp2SquareStandard.lean",
        "tests/runner/generate_bls_fp2_square_standard_sail.py",
        "tests/runner/generate_riscv64_sail_decode.py",
        "tests/runner/check_bls_fp2_square_standard_native.sh",
        "tests/runner/check_bls_fp2_square_standard_vectors.py",
        "tests/generator/bls_fp2_square.py",
        "tests/runner/test_bls_fp2_square_standard_linked_images.py",
        "tests/runner/test_bls_fp2_square_registration.py",
    ),
    "bls-fp2-sub": (
        "Proofs.BlsFp2SubStandardEqual",
        "tests/runner/lean/BlsFp2SubVectors.lean",
        "tests/runner/lean/CheckBlsFp2Sub.lean",
        "tests/runner/lean/ExpectedBlsFp2SubStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
    ),
    "bls-fp6-add": (
        "Proofs.BlsFp6AddStandardEqual",
        "tests/runner/lean/BlsFp6AddVectors.lean",
        "tests/runner/lean/CheckBlsFp6Add.lean",
        "tests/runner/lean/ExpectedBlsFp6AddStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
        "tests/runner/check_bls_fp6_add_standard_native.sh",
        "tests/runner/check_bls_fp6_add_standard_vectors.py",
        "tests/runner/test_bls_fp6_add_standard_linked_images.py",
    ),
    "bls-fp6-mul": (
        "Proofs.BlsFp6MulEqual",
        "tests/runner/lean/ExpectedBlsFp6MulStandard.lean",
        "tests/runner/lean/BlsFp6MulVectors.lean",
        "tests/runner/lean/CheckBlsFp6Mul.lean",
    ),
    "bls-fp6-mul-v": (
        "Proofs.BlsFp6MulVEqual",
        "tests/runner/lean/BlsFp6MulVVectors.lean",
        "tests/runner/lean/CheckBlsFp6MulV.lean",
    ),
    "bls-fp6-neg": (
        "Proofs.BlsFp6NegStandardEqual",
        "tests/runner/lean/BlsFp6NegVectors.lean",
        "tests/runner/lean/CheckBlsFp6Neg.lean",
    ),
    "bls-fp6-sub": (
        "Proofs.BlsFp6SubStandardEqual",
        "tests/runner/lean/BlsFp6SubVectors.lean",
        "tests/runner/lean/CheckBlsFp6Sub.lean",
        "tests/runner/lean/ExpectedBlsFp6SubStandard.lean",
        "tests/runner/generate_riscv64_sail_decode.py",
        "tests/runner/check_bls_fp6_sub_standard_native.sh",
        "tests/runner/check_bls_fp6_sub_standard_vectors.py",
        "tests/generator/bls_fp6_sub.py",
        "tests/runner/test_bls_fp6_sub_standard_linked_images.py",
    ),
    "bls-g1-double": (
        "Proofs.BlsG1DoubleEqual",
        "tests/runner/lean/BlsG1DoubleVectors.lean",
        "tests/runner/lean/CheckBlsG1Double.lean",
    ),
    "bls-g1-add": (
        "Proofs.BlsG1AddCanonicalEqual",
        "tests/runner/lean/ExpectedBlsG1AddCanonical.lean",
        "tests/runner/lean/CheckBlsG1AddStandardARM.lean",
        "tests/runner/lean/CheckBlsG1AddStandardRISCV.lean",
        "tests/runner/lean/CheckBlsG1AddStandardX86.lean",
        "tests/runner/lean/CheckBlsG1AddStandardADX.lean",
        "tests/runner/lean/CheckBlsG1AddSail.lean",
    ),
    "bls-g1-add-select": (
        "Proofs.BlsG1AddSelectEqual",
        "tests/runner/lean/BlsG1AddSelectVectors.lean",
        "tests/runner/lean/CheckBlsG1AddSelect.lean",
    ),
    "bls-g1-add-affine": (
        "Proofs.BlsG1AddAffineEqual",
        "tests/runner/lean/ExpectedBlsG1AddAffine.lean",
        "tests/runner/lean/BlsG1AddAffineVectors.lean",
        "tests/runner/lean/CheckBlsG1AddAffine.lean",
    ),
    "bls-g2-in-subgroup": (
        "Proofs.BlsG2InSubgroupEqual",
        "tests/runner/lean/ExpectedBlsG2InSubgroupStandard.lean",
        "tests/runner/lean/BlsG2InSubgroupVectors.lean",
        "tests/runner/lean/CheckBlsG2InSubgroup.lean",
    ),
    "bls-g2-uncompress": (
        "Proofs.BlsG2UncompressEqual",
        "tests/runner/lean/ExpectedBlsG2Uncompress.lean",
        "tests/runner/lean/BlsG2UncompressVectors.lean",
        "tests/runner/lean/CheckBlsG2Uncompress.lean",
    ),
    "bls-g2-decode": (
        "Proofs.BlsG2DecodeEqual",
        "tests/runner/lean/ExpectedBlsG2Decode.lean",
        "tests/runner/lean/BlsG2DecodeVectors.lean",
        "tests/runner/lean/CheckBlsG2Decode.lean",
    ),
    "bls-clear-cofactor": (
        "Proofs.BlsClearCofactorEqual",
        "tests/runner/lean/ExpectedBlsClearCofactorStandard.lean",
        "tests/runner/lean/BlsClearCofactorVectors.lean",
        "tests/runner/lean/CheckBlsClearCofactor.lean",
    ),
    "bls-g2-mul-neg-x": (
        "Proofs.BlsG2MulNegXEqual",
        "tests/runner/lean/ExpectedBlsG2MulNegXStandard.lean",
        "tests/runner/lean/BlsG2MulNegXVectors.lean",
        "tests/runner/lean/CheckBlsG2MulNegX.lean",
    ),
    "bls-g2-mul": (
        "Proofs.BlsG2MulEqual",
        "tests/runner/lean/ExpectedBlsG2MulStandard.lean",
        "tests/runner/lean/BlsG2MulVectors.lean",
        "tests/runner/lean/CheckBlsG2Mul.lean",
    ),
    "bls-miller-double": (
        "Proofs.BlsMillerDoubleEqual",
        "tests/runner/lean/ExpectedBlsMillerDoubleStandard.lean",
        "tests/runner/lean/BlsMillerDoubleVectors.lean",
        "tests/runner/lean/CheckBlsMillerDouble.lean",
    ),
    "bls-xmd": (
        "Proofs.BlsXmdEqual",
        "tests/runner/lean/ExpectedBlsXmdStandard.lean",
        "tests/runner/lean/BlsXmdVectors.lean",
        "tests/runner/lean/CheckBlsXmd.lean",
    ),
    "bls-expand-message-xmd": (
        "Proofs.BlsExpandMessageXmdEqual",
        "tests/runner/lean/ExpectedBlsExpandMessageXmdStandard.lean",
        "tests/runner/lean/BlsExpandMessageXmdVectors.lean",
        "tests/runner/lean/CheckBlsExpandMessageXmd.lean",
    ),
    "bls-fast-verify": (
        "Proofs.BlsFastVerifyEqual",
        "tests/runner/lean/ExpectedBlsFastVerifyStandard.lean",
        "tests/runner/lean/BlsFastVerifyVectors.lean",
        "tests/runner/lean/CheckBlsFastVerify.lean",
    ),
    "kzg-verify-blob-kzg-proof": (
        "Proofs.KzgVerifyBlobKzgProofEqual",
        "tests/runner/lean/ExpectedKzgVerifyBlobKzgProofStandard.lean",
        "tests/runner/lean/KzgVerifyBlobKzgProofVectors.lean",
        "tests/runner/lean/CheckKzgVerifyBlobKzgProof.lean",
    ),
    "kzg-verify-kzg-proof": (
        "Proofs.KzgVerifyKzgProofEqual",
        "tests/runner/lean/ExpectedKzgVerifyKzgProofStandard.lean",
        "tests/runner/lean/KzgVerifyKzgProofVectors.lean",
        "tests/runner/lean/CheckKzgVerifyKzgProof.lean",
    ),
    "kzg-verify-impl": (
        "Proofs.KzgVerifyImplEqual",
        "tests/runner/lean/ExpectedKzgVerifyImplStandard.lean",
        "tests/runner/lean/KzgVerifyImplVectors.lean",
        "tests/runner/lean/CheckKzgVerifyImpl.lean",
    ),
    "kzg-trusted-setup-of-bytes": (
        "Proofs.KzgTrustedSetupOfBytesEqual",
        "tests/runner/lean/ExpectedKzgTrustedSetupOfBytesStandard.lean",
        "tests/runner/lean/KzgTrustedSetupOfBytesVectors.lean",
        "tests/runner/lean/CheckKzgTrustedSetupOfBytes.lean",
    ),
    "bls-eth-fast-aggregate-verify": (
        "Proofs.BlsEthFastAggregateVerifyEqual",
        "tests/runner/lean/ExpectedBlsEthFastAggregateVerifyStandard.lean",
        "tests/runner/lean/BlsEthFastAggregateVerifyVectors.lean",
        "tests/runner/lean/CheckBlsEthFastAggregateVerify.lean",
    ),
    "bls-fast-aggregate-verify-cached": (
        "Proofs.BlsFastAggregateVerifyCachedEqual",
        "tests/runner/lean/ExpectedBlsFastAggregateVerifyCachedStandard.lean",
        "tests/runner/lean/BlsFastAggregateVerifyCachedVectors.lean",
        "tests/runner/lean/CheckBlsFastAggregateVerifyCached.lean",
    ),
    "bls-fast-aggregate-verify": (
        "Proofs.BlsFastAggregateVerifyEqual",
        "tests/runner/lean/ExpectedBlsFastAggregateVerifyStandard.lean",
        "tests/runner/lean/BlsFastAggregateVerifyVectors.lean",
        "tests/runner/lean/CheckBlsFastAggregateVerify.lean",
    ),
    "bls-verify": (
        "Proofs.BlsVerifyEqual",
        "tests/runner/lean/ExpectedBlsVerifyStandard.lean",
        "tests/runner/lean/BlsVerifyVectors.lean",
        "tests/runner/lean/CheckBlsVerify.lean",
    ),
    "bls-core-verify": (
        "Proofs.BlsCoreVerifyEqual",
        "tests/runner/lean/ExpectedBlsCoreVerifyStandard.lean",
        "tests/runner/lean/BlsCoreVerifyVectors.lean",
        "tests/runner/lean/CheckBlsCoreVerify.lean",
    ),
    "bls-core-verify-point": (
        "Proofs.BlsCoreVerifyPointEqual",
        "tests/runner/lean/ExpectedBlsCoreVerifyPointStandard.lean",
        "tests/runner/lean/BlsCoreVerifyPointVectors.lean",
        "tests/runner/lean/CheckBlsCoreVerifyPoint.lean",
    ),
    "bls-pairing-check": (
        "Proofs.BlsPairingCheckEqual",
        "tests/runner/lean/ExpectedBlsPairingCheckStandard.lean",
        "tests/runner/lean/BlsPairingCheckVectors.lean",
        "tests/runner/lean/CheckBlsPairingCheck.lean",
    ),
    "bls-miller-loop": (
        "Proofs.BlsMillerLoopEqual",
        "tests/runner/lean/ExpectedBlsMillerLoopStandard.lean",
        "tests/runner/lean/BlsMillerLoopVectors.lean",
        "tests/runner/lean/CheckBlsMillerLoop.lean",
    ),
    "bls-sign": (
        "Proofs.BlsSignEqual",
        "tests/runner/lean/ExpectedBlsSignStandard.lean",
        "tests/runner/lean/BlsSignVectors.lean",
        "tests/runner/lean/CheckBlsSign.lean",
    ),
    "bls-hash-to-g2": (
        "Proofs.BlsHashToG2Equal",
        "tests/runner/lean/ExpectedBlsHashToG2Standard.lean",
        "tests/runner/lean/BlsHashToG2Vectors.lean",
        "tests/runner/lean/CheckBlsHashToG2.lean",
    ),
    "bls-hash-to-g2-point": (
        "Proofs.BlsHashToG2PointEqual",
        "tests/runner/lean/ExpectedBlsHashToG2PointStandard.lean",
        "tests/runner/lean/BlsHashToG2PointVectors.lean",
        "tests/runner/lean/CheckBlsHashToG2Point.lean",
    ),
    "bls-simple-swu": (
        "Proofs.BlsSimpleSwuEqual",
        "tests/runner/lean/ExpectedBlsSimpleSwuStandard.lean",
        "tests/runner/lean/BlsSimpleSwuVectors.lean",
        "tests/runner/lean/CheckBlsSimpleSwu.lean",
    ),
    "bls-aggregate": (
        "Proofs.BlsAggregateEqual",
        "tests/runner/lean/ExpectedBlsAggregateStandard.lean",
        "tests/runner/lean/BlsAggregateVectors.lean",
        "tests/runner/lean/CheckBlsAggregate.lean",
    ),
    "bls-miller-add": (
        "Proofs.BlsMillerAddEqual",
        "tests/runner/lean/ExpectedBlsMillerAddStandard.lean",
        "tests/runner/lean/BlsMillerAddVectors.lean",
        "tests/runner/lean/CheckBlsMillerAdd.lean",
    ),
    "bls-g2-add": (
        "Proofs.BlsG2AddEqual",
        "tests/runner/lean/ExpectedBlsG2AddStandard.lean",
        "tests/runner/lean/BlsG2AddVectors.lean",
        "tests/runner/lean/CheckBlsG2Add.lean",
    ),
    "bls-g2-double": (
        "Proofs.BlsG2DoubleEqual",
        "tests/runner/lean/ExpectedBlsG2DoubleStandard.lean",
        "tests/runner/lean/BlsG2DoubleVectors.lean",
        "tests/runner/lean/CheckBlsG2Double.lean",
    ),
    "bls-g1-neg": (
        "Proofs.BlsG1NegCanonicalEqual",
        "tests/runner/lean/BlsG1NegVectors.lean",
        "tests/runner/lean/CheckBlsG1Neg.lean",
        "tests/runner/lean/CheckBlsG1NegBridge.lean",
        "tests/runner/lean/ExpectedBlsG1NegCanonical.lean",
    ),
    "bls-g2-neg": (
        "Proofs.BlsG2NegEqual",
        "tests/runner/lean/BlsG2NegVectors.lean",
        "tests/runner/lean/CheckBlsG2Neg.lean",
    ),
    "kzg-domain": (
        "Proofs.KzgDomain",
        "tests/runner/lean/ExpectedKzgDomain.lean",
        "tests/runner/lean/KzgDomainExpectedVectors.lean",
        "tests/runner/lean/CheckKzgDomain.lean",
        "tests/runner/lean/CheckKzgDomainBridge.lean",
    ),
    "kzg-bit-reversal": (
        "Proofs.KzgBitReversalEqual",
        "tests/runner/lean/ExpectedKzgBitReversal.lean",
        "tests/runner/lean/KzgBitReversalVectors.lean",
        "tests/runner/lean/CheckKzgBitReversal.lean",
        "tests/runner/lean/CheckKzgBitReversalBridge.lean",
    ),
    "kzg-shift-vals": (
        "Proofs.KzgShiftVals",
        "lean/Proofs/KzgShiftVals/Vectors.lean",
        "tests/runner/lean/CheckKzgShiftVals.lean",
    ),
    "kzg-fr-from-bytes": (
        "Proofs.KzgFrFromBytes",
        "tests/runner/lean/KzgFrFromBytesVectors.lean",
        "tests/runner/lean/CheckKzgFrFromBytes.lean",
    ),
    "bls-secret-key": (
        "Proofs.BlsSecretKey",
        "tests/runner/lean/BlsSecretKeyVectors.lean",
        "tests/runner/lean/CheckBlsSecretKey.lean",
    ),
    "kzg-blob-to-poly": (
        "Proofs.KzgBlobToPoly",
        "tests/runner/lean/KzgBlobToPolyVectors.lean",
        "tests/runner/lean/CheckKzgBlobToPoly.lean",
    ),
    "kzg-challenge": (
        "Proofs.KzgChallenge",
        "tests/runner/lean/KzgChallengeVectors.lean",
        "tests/runner/lean/CheckKzgChallenge.lean",
    ),
    "kzg-cell-challenge": (
        "Proofs.KzgCellChallenge",
        "tests/runner/lean/KzgCellChallengeVectors.lean",
        "tests/runner/lean/CheckKzgCellChallenge.lean",
    ),
    "kzg-fr-from-digest": (
        "Proofs.KzgFrFromDigest",
        "tests/runner/lean/KzgFrFromDigestVectors.lean",
        "tests/runner/lean/CheckKzgFrFromDigest.lean",
    ),
    "kzg-fr-from-u64": (
        "Proofs.KzgFrFromU64",
        "tests/runner/lean/KzgFrFromU64Vectors.lean",
        "tests/runner/lean/CheckKzgFrFromU64.lean",
    ),
    "kzg-fr-inverse": (
        "Proofs.KzgFrInverse",
        "tests/runner/lean/ExpectedKzgFrInverse.lean",
        "lean/Proofs/KzgFrInverse/Vectors.lean",
        "tests/runner/lean/CheckKzgFrInverse.lean",
    ),
    "kzg-fr-neg": (
        "Proofs.KzgFrNegEqual",
        "tests/runner/lean/KzgFrNegVectors.lean",
        "tests/runner/lean/CheckKzgFrNeg.lean",
    ),
    "kzg-fr-pow": (
        "Proofs.KzgFrPow",
        "tests/runner/lean/ExpectedKzgFrPow.lean",
        "lean/Proofs/KzgFrPow/Vectors.lean",
        "tests/runner/lean/CheckKzgFrPow.lean",
    ),
    "kzg-roots-of-unity": (
        "Proofs.KzgRootsOfUnity",
        "tests/runner/lean/ExpectedKzgRootsOfUnity.lean",
        "lean/Proofs/KzgRootsOfUnity/Vectors.lean",
        "tests/runner/lean/CheckKzgRootsOfUnity.lean",
    ),
    "poly1305": (
        "Proofs.Poly1305",
        "tests/runner/lean/CheckPoly1305.lean",
    ),
    "sha512-init": (
        "Proofs.SHA512Init",
        "tests/runner/lean/ExpectedSHA512Init.lean",
        "tests/runner/lean/SHA512InitVectors.lean",
        "tests/runner/lean/CheckSHA512Init.lean",
    ),
    "x25519-mul-a24": (
        "Proofs.X25519MulA24",
        "tests/runner/lean/X25519MulA24Vectors.lean",
        "tests/runner/lean/CheckX25519MulA24.lean",
    ),
    "aead": (
        "Proofs.ChaCha20Poly1305",
        "tests/runner/lean/CheckChaCha20Poly1305.lean",
    ),
    "aes128-ghash": (
        "Proofs.AES128GHASHEqual",
        "tests/runner/lean/AES128GhashVectors.lean",
        "tests/runner/lean/CheckAES128Ghash.lean",
    ),
    "chacha": (
        "Proofs.ChaCha20",
        "tests/runner/lean/CheckChaCha20.lean",
    ),
    "curve25519-sub": (
        "lean/Proofs/Ed25519SubEqual.lean",
        "tests/runner/lean/CheckEd25519FeSub.lean",
        "tests/runner/lean/CheckEd25519SubRFC.lean",
        "tests/runner/check_ed25519_fe_sub_supporting_proofs.sh",
        "tests/runner/test_ed25519_fe_sub_gate.py",
    ),
    "hkdf": (
        "Proofs.HKDFSHA256",
        "tests/runner/lean/CheckHkdfSHA256.lean",
    ),
    "hmac": (
        "Proofs.HMACSHA256",
        "tests/runner/lean/CheckHmacSHA256.lean",
    ),
    "keccak": (
        "Proofs.Keccak256",
        "tests/runner/lean/CheckKeccak256.lean",
    ),
    "kzg-cell-indices": (
        "Proofs.KzgCellIndices",
        "tests/runner/lean/KzgCellIndicesVectors.lean",
        "tests/runner/lean/CheckKzgCellIndices.lean",
    ),
    "modular-add": (
        "Proofs.ModularAdd",
        "tests/runner/lean/ExpectedSecp256k1ModAdd.lean",
        "tests/runner/lean/CheckEd25519ScalarAddReference.lean",
        "tests/runner/lean/ModularAddVectors.lean",
        "tests/runner/lean/CheckModularAdd.lean",
    ),
    "modular-sub": (
        "Proofs.ModularSub",
        "tests/runner/lean/ExpectedSecp256k1ModSub.lean",
        "tests/runner/lean/ModularSubVectors.lean",
        "tests/runner/lean/CheckModularSub.lean",
    ),
    "p256-mod-mul": (
        "Proofs.P256ModMulEqual",
        "tests/runner/lean/P256ModMulVectors.lean",
        "tests/runner/lean/CheckP256ModMul.lean",
    ),
    "secp256k1-mod-mul": (
        "Proofs.Secp256k1ModMul",
        "tests/runner/lean/ExpectedSecp256k1ModMul.lean",
        "tests/runner/lean/P256ModMulVectors.lean",
        "tests/runner/lean/CheckSecp256k1ModMul.lean",
    ),
    "p256-mod-pow": (
        "Proofs.P256ModPowEqual",
        "tests/runner/lean/ExpectedP256ModPow.lean",
        "tests/runner/lean/P256ModPowRecords.lean",
        "tests/runner/lean/P256ModPowVectors.lean",
        "tests/runner/lean/CheckP256ModPow.lean",
    ),
    "p256-sign": (
        "Proofs.P256Sign",
        "tests/runner/lean/ExpectedP256Sign.lean",
        "tests/runner/lean/CheckP256Sign.lean",
    ),
    "p256-verify": (
        "Proofs.P256Verify",
        "tests/runner/lean/ExpectedP256Verify.lean",
        "tests/runner/lean/CheckP256Verify.lean",
    ),
    "secp256k1-sign": (
        "Proofs.Secp256k1Sign",
        "tests/runner/lean/ExpectedSecp256k1Sign.lean",
        "tests/runner/lean/CheckSecp256k1Sign.lean",
    ),
    "secp256k1-verify": (
        "Proofs.Secp256k1Verify",
        "tests/runner/lean/ExpectedSecp256k1Verify.lean",
        "tests/runner/lean/CheckSecp256k1Verify.lean",
    ),
    "secp256k1-ecdh": (
        "Proofs.Secp256k1ECDH",
        "tests/runner/lean/ExpectedSecp256k1ECDH.lean",
        "tests/runner/lean/CheckSecp256k1ECDH.lean",
    ),
    "secp256k1-decompress": (
        "Proofs.Secp256k1Decompress",
        "tests/runner/lean/ExpectedSecp256k1Decompress.lean",
        "tests/runner/lean/CheckSecp256k1Decompress.lean",
    ),
    "secp256k1-lift-x": (
        "Proofs.Secp256k1LiftX",
        "tests/runner/lean/ExpectedSecp256k1LiftX.lean",
        "tests/runner/lean/CheckSecp256k1LiftX.lean",
    ),
    "secp256k1-public-key": (
        "Proofs.Secp256k1PublicKey",
        "tests/runner/lean/ExpectedSecp256k1PublicKey.lean",
        "tests/runner/lean/CheckSecp256k1PublicKey.lean",
    ),
    "secp256k1-point-mul": (
        "Proofs.Secp256k1PointMul",
        "tests/runner/lean/ExpectedSecp256k1PointMul.lean",
        "tests/runner/lean/CheckSecp256k1PointMul.lean",
    ),
    "secp256k1-point-add": (
        "Proofs.Secp256k1PointAdd",
        "tests/runner/lean/ExpectedSecp256k1PointAdd.lean",
        "tests/runner/lean/CheckSecp256k1PointAdd.lean",
    ),
    "secp256k1-point-double": (
        "Proofs.Secp256k1PointDouble",
        "tests/runner/lean/ExpectedSecp256k1PointDouble.lean",
        "tests/runner/lean/CheckSecp256k1PointDouble.lean",
    ),
    "secp256k1-point-affine": (
        "Proofs.Secp256k1PointAffine",
        "tests/runner/lean/ExpectedSecp256k1PointAffine.lean",
        "tests/runner/lean/CheckSecp256k1PointAffine.lean",
    ),
    "secp256k1-mod-pow": (
        "Proofs.Secp256k1ModPow",
        "tests/runner/lean/ExpectedSecp256k1ModPow.lean",
        "tests/runner/lean/P256ModPowVectors.lean",
        "tests/runner/lean/CheckSecp256k1ModPow.lean",
    ),
    "p256-ecdh": (
        "Proofs.P256ECDHEqual",
        "tests/runner/lean/ExpectedP256ECDH.lean",
        "tests/runner/lean/GenerateP256ECDH.lean",
        "tests/runner/check_p256_key_trace.py",
        "tests/runner/p256_key_evidence.py",
        "tests/runner/lean/P256ECDHVectors.lean",
        "tests/runner/lean/CheckP256ECDH.lean",
    ),
    "p256-point-load": (
        "Proofs.P256PointLoadEqual",
        "tests/runner/lean/P256PointLoadVectors.lean",
        "tests/runner/lean/CheckP256PointLoad.lean",
    ),
    "p256-point-double": (
        "Proofs.P256PointDoubleEqual",
        "tests/runner/lean/ExpectedP256PointDouble.lean",
        "tests/runner/lean/GenerateP256PointDouble.lean",
        "tests/runner/lean/CheckP256PointDoubleEthLib.lean",
        "tests/runner/lean/P256PointDoubleVectors.lean",
        "tests/runner/lean/CheckP256PointDouble.lean",
    ),
    "p256-point-add": (
        "Proofs.P256PointAddEqual",
        "tests/runner/lean/ExpectedP256PointAdd.lean",
        "tests/runner/lean/GenerateP256PointAdd.lean",
        "tests/runner/lean/P256PointAddVectors.lean",
        "tests/runner/lean/CheckP256PointAdd.lean",
        "tests/runner/lean/CheckP256PointAddEthLib.lean",
        "tests/runner/test_p256_point_add_bridge_gate.py",
    ),
    "p256-point-affine": (
        "Proofs.P256PointAffineEqual",
        "tests/runner/lean/ExpectedP256PointAffine.lean",
        "tests/runner/lean/GenerateP256PointAffine.lean",
        "tests/runner/lean/CheckP256PointAffineEthLib.lean",
        "tests/runner/lean/P256PointAffineVectors.lean",
        "tests/runner/lean/CheckP256PointAffine.lean",
    ),
    "p256-public-key": (
        "Proofs.P256PublicKeyEqual",
        "tests/runner/lean/ExpectedP256PublicKey.lean",
        "tests/runner/lean/CheckP256PublicKey.lean",
        "tests/runner/lean/CheckP256PublicKeyBridge.lean",
        "tests/runner/lean/GenerateP256PublicKey.lean",
        "tests/runner/check_p256_key_trace.py",
        "tests/runner/p256_key_evidence.py",
    ),
    "p256-point-mul": (
        "Proofs.P256PointMulEqual",
        "tests/runner/lean/ExpectedP256PointMul.lean",
        "tests/runner/lean/GenerateP256PointMul.lean",
        "tests/runner/lean/P256PointMulVectors.lean",
        "tests/runner/lean/CheckP256PointMul.lean",
        "tests/runner/lean/CheckP256PointMulEthLib.lean",
        "tests/runner/test_p256_point_mul_bridge_gate.py",
    ),
    "x25519-add": (
        "Proofs.Ed25519FreezeEqual",
        "lean/Proofs/X25519AddStandardEqual.lean",
        "tests/runner/lean/ExpectedX25519Add.lean",
        "tests/runner/test_x25519_add_registration.py",
        "tests/runner/lean/X25519AddVectors.lean",
        "tests/runner/lean/CheckX25519Add.lean",
        "lean/Proofs/Ed25519FeAddEqual.lean",
        "tests/runner/lean/CheckEd25519FeAdd.lean",
        "tests/runner/lean/CheckEd25519AddRFC.lean",
        "tests/runner/test_ed25519_fe_add_gate.py",
        "tests/runner/lean/Ed25519FeFreezeVectors.lean",
        "tests/runner/lean/CheckEd25519FeFreeze.lean",
    ),
    "x25519-cswap": (
        "Proofs.X25519Cswap",
        "tests/runner/lean/X25519CswapVectors.lean",
        "tests/runner/lean/CheckX25519Cswap.lean",
    ),
    "x25519-invert": (
        "Proofs.X25519Invert",
        "tests/runner/lean/ExpectedX25519Invert.lean",
        "tests/runner/lean/CheckX25519Invert.lean",
        "tests/runner/lean/X25519InvertVectors.lean",
    ),
    "x25519-mul": (
        "Proofs.X25519MulStandard",
        "tests/runner/lean/ExpectedX25519Mul.lean",
        "tests/runner/lean/X25519MulVectors.lean",
        "Proofs.Ed25519FeMul",
        "tests/runner/lean/Curve25519FieldMulVectors.lean",
        "tests/runner/lean/CheckX25519Mul.lean",
        "tests/runner/lean/CheckEd25519FeMul.lean",
    ),
}
PROOF_JOBS = {
    "aes128-core": "ctr",
    "aes128-ctr": "ctr",
    "chacha20": "chacha",
    "chacha20-poly1305": "aead",
    "ed25519-fe-add": "x25519-add",
    "ed25519-fe-freeze": "x25519-add",
    "ed25519-fe-mul": "x25519-mul",
    "ed25519-fe-sub": "curve25519-sub",
    "ed25519-scalar-add": "modular-add",
    "ed25519-scalar-sub": "modular-sub",
    "hkdf-sha256": "hkdf",
    "hmac-sha256": "hmac",
    "keccak-256": "keccak",
    "p256-mod-add": "modular-add",
    "p256-mod-sub": "modular-sub",
    "secp256k1-mod-add": "modular-add",
    "secp256k1-mod-sub": "modular-sub",
}
RUNNER_NAMES = {
    "ctr": "aes128_ctr",
    "aead": "chacha20_poly1305",
    "chacha": "chacha20",
}


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def requirement_sections(document, functions, *, include_unrelated_contents=True):
    """Select the function contracts and their named in-document dependencies."""
    sections = {}
    shared = []
    shared_dependencies = []
    for section in re.split(r"(?m)(?=^## )", document):
        heading = section.partition("\n")[0]
        if heading == "## Results":
            continue
        match = re.fullmatch(r"## Function `(crypto_[a-z0-9_]+)`", heading)
        if match:
            if match[1] in sections:
                return None
            sections[match[1]] = section
        else:
            shared.append(section)
            describes_users = (heading in ("## Contents", "## Test vectors")
                               or heading.startswith(("## Type `", "## Constant `")))
            if not describes_users:
                shared_dependencies.extend(re.findall(r"\bcrypto_[a-z0-9_]+\b", section))
    if not functions or any(name not in sections for name in functions):
        return None
    selected = {}
    todo = [*functions, *shared_dependencies]
    while todo:
        name = todo.pop()
        if name in sections and name not in selected:
            selected[name] = sections[name]
            todo.extend(re.findall(r"\bcrypto_[a-z0-9_]+\b", sections[name]))
    if not include_unrelated_contents:
        unrelated = sections.keys() - selected.keys()
        navigation = re.compile(r"(?m)^- \[`(crypto_[a-z0-9_]+)`\]\(#function-\1\): [^\n]+\n")
        shared = [navigation.sub(lambda link: "" if link[1] in unrelated else link[0], section)
                  if section.startswith("## Contents\n") else section for section in shared]
    return sha(canonical({"version": 1, "shared": shared, "contracts": selected}))


def job_name(proof_name):
    return PROOF_JOBS.get(proof_name, proof_name)


def expand_setup_steps(workflow):
    """Expand ci.yml's whole-step aliases for the per-job replay digest.

    Keep the original step text, including the Lean version and checksum.
    Only a complete step can be shared. Unknown references cannot use a
    previously verified job.
    """
    anchors = {}

    def expand(match):
        name, body, alias = match.groups()
        if alias is not None:
            if alias not in anchors:
                raise Ineligible(f"unresolved CI step alias: {alias}")
            return anchors[alias]
        if name in anchors or not body.startswith(("        name: ", "        uses: ")):
            raise Ineligible(f"invalid CI step anchor: {name}")
        anchors[name] = "      - " + body[8:]
        return anchors[name]

    expanded = re.sub(r"^      - (?:&([\w-]+)\n((?:        [^\n]*\n)+)|\*([\w-]+)\n)",
                      expand, workflow, flags=re.M)
    if re.search(r"^      - [*&]", expanded, re.M):
        raise Ineligible("unsupported shared CI step")
    return expanded


def keys(root, build, name, statement, requirements, claims, scoped_requirements=None,
         navigation_requirements=None):
    job_id = job_name(name)
    if job_id not in RECIPES:
        raise Ineligible(f"{name} has no replay recipe")
    module, *inputs = RECIPES[job_id]
    runner = RUNNER_NAMES.get(job_id, job_id.replace("-", "_"))
    inputs.append(f"tests/runner/check_{runner}_supporting_proofs.sh")
    expected_module = re.match(r"^import (Proofs\.[\w.]+)\n", statement)
    if expected_module is None:
        raise Ineligible(f"unrecognized external statement import for {name}")
    # The dispatch step, release checksum and Lean-side commands are part of
    # the recipe. Changes to other jobs leave this job's identity stable.
    workflow = (root / ".github/workflows/ci.yml").read_text()
    workflow = expand_setup_steps(workflow)
    job = re.search(rf"^  {re.escape(job_id)}-proofs:\n.*?(?=^  [\w-]+:|\Z)", workflow, re.M | re.S)
    if job is None:
        raise Ineligible(f"missing {name} producer job")
    vector_files = VECTOR_FILES.get(job_id, ())
    vectors = {}
    if vector_files:
        try:
            hashes = json.loads((build / VECTOR_HASHES).read_bytes())
            vectors = {name: hashes[name] for name in vector_files}
        except (OSError, KeyError, TypeError, ValueError) as err:
            raise Ineligible(f"missing exact vector inputs for {job_id}") from err
        if any(not isinstance(value, str) or re.fullmatch(r"[a-f0-9]{64}", value) is None
               for value in vectors.values()):
            raise Ineligible(f"invalid vector hashes for {job_id}")
    data = {
        "vectors": vectors,
        "source": source_identity(root, (module, expected_module[1]), inputs),
        "job": sha(job[0].encode()),
        "standard": json.loads((root / "lean/verification-scope.json").read_bytes())["standard"],
        "requirements": requirements,
        "statement": sha(statement.encode()),
        "claims": claims,
    }
    full = sha(canonical(data))
    def scoped(requirements, version):
        if requirements is None:
            return None
        return sha(canonical({**data, "requirements": requirements, "requirements_scope_version": version}))
    return full, scoped(scoped_requirements, 1), scoped(navigation_requirements, 2)


def key(root, build, name, statement, requirements, claims):
    return keys(root, build, name, statement, requirements, claims)[0]


def github_api(repository, path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{repository}/{path}"]))


def context():
    repository = os.environ["GITHUB_REPOSITORY"]
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    if event["repository"]["full_name"] != repository:
        raise ValueError("GitHub event repository differs")
    return repository, event["repository"]["id"], event["repository"]["default_branch"]


def valid_run(run, workflow_id, repository, repo_id, branch):
    return (
        type(workflow_id) is int
        and run.get("workflow_id") == workflow_id
        and run.get("path", "").split("@", 1)[0] == f".github/workflows/{WORKFLOW}"
        and run.get("event") in {"workflow_run", "workflow_dispatch"}
        and run.get("status") == "completed"
        and run.get("conclusion") == "success"
        and run.get("head_branch") == branch
        and all(run.get(field, {}).get("full_name") == repository and run[field].get("id") == repo_id
                for field in ("repository", "head_repository"))
    )


def downloaded_index(repository, run_id):
    with tempfile.TemporaryDirectory(prefix="verified-lean-replay-") as directory:
        subprocess.run(["gh", "run", "download", str(run_id), "-R", repository,
                        "-n", INDEX, "-D", directory], check=True, stdout=subprocess.DEVNULL)
        proofs = {}
        for path in sorted(Path(directory).glob("*.json")):
            if path.is_symlink() or not path.is_file() or path.stat().st_size > 4096:
                raise ValueError("invalid verified replay artifact")
            data = json.loads(path.read_bytes())
            fields = {"version", "proof", "key", "commit"}
            optional = {"scope_key", "scope_key_v2"}
            if (type(data) is not dict or not fields <= data.keys() <= fields | optional
                    or type(data["version"]) is not int or data["version"] != 1 or data["proof"] != path.stem
                    or not re.fullmatch(r"[a-f0-9]{64}", data["key"])
                    or not re.fullmatch(r"[a-f0-9]{40}", data["commit"])
                    or any(not isinstance(data[field], str) or not re.fullmatch(r"[a-f0-9]{64}", data[field])
                           for field in optional.intersection(data))):
                raise ValueError("invalid verified replay record")
            proofs[path.stem] = {**data, "run_id": run_id}
        return {"run_id": run_id, "proofs": proofs}


def include_previous(latest, previous):
    missing = {name: record for name, record in previous["proofs"].items() if name not in latest["proofs"]}
    if not missing:
        return latest
    return {**latest, "previous_run_id": previous["run_id"], "proofs": latest["proofs"] | missing}


def select_index():
    repository, repo_id, branch = context()
    workflow = github_api(repository, f"actions/workflows/{WORKFLOW}")
    if workflow.get("path") != f".github/workflows/{WORKFLOW}":
        raise ValueError("registered verifier workflow differs")
    runs = github_api(repository, f"actions/workflows/{WORKFLOW}/runs?status=success&per_page=12")
    latest = None
    for run in runs["workflow_runs"]:
        if not valid_run(run, workflow["id"], repository, repo_id, branch):
            continue
        run_id = run["id"]
        artifacts = github_api(repository, f"actions/runs/{run_id}/artifacts?name={INDEX}")
        if any(item.get("name") == INDEX and not item.get("expired", True) for item in artifacts["artifacts"]):
            index = downloaded_index(repository, run_id)
            if latest is not None:
                return include_previous(latest, index)
            latest = index
    return latest


def verify_index(untrusted):
    run_id = untrusted.get("run_id") if isinstance(untrusted, dict) else None
    if type(run_id) is not int or run_id <= 0:
        raise ValueError("missing trusted replay run identity")
    previous_run_id = untrusted.get("previous_run_id")
    if "previous_run_id" in untrusted and (
            type(previous_run_id) is not int or previous_run_id <= 0 or previous_run_id == run_id):
        raise ValueError("invalid previous replay run identity")
    repository, repo_id, branch = context()
    workflow = github_api(repository, f"actions/workflows/{WORKFLOW}")

    def authenticate(selected_id):
        run = github_api(repository, f"actions/runs/{selected_id}")
        if not valid_run(run, workflow["id"], repository, repo_id, branch):
            raise ValueError("replay evidence did not come from the protected verifier")
        return downloaded_index(repository, selected_id)

    trusted = authenticate(run_id)
    if previous_run_id is not None:
        trusted = include_previous(trusted, authenticate(previous_run_id))
    if trusted != untrusted:
        raise ValueError("verified replay index differs")
    return trusted


def matches(record, name, identity, scope=None, scope_v2=None):
    return (isinstance(record, dict) and record.get("proof") == name
            and (record.get("key") == identity
                 or (scope is not None and record.get("scope_key") == scope)
                 or (scope_v2 is not None and record.get("scope_key_v2") == scope_v2)))


def lookup(index, name, identity, scope=None, scope_v2=None):
    record = index.get("proofs", {}).get(name)
    if matches(record, name, identity, scope, scope_v2):
        return record
    return None


def verify(record, name, identity, index, scope=None, scope_v2=None):
    if type(record) is not dict or type(record.get("run_id")) is not int or record["run_id"] <= 0:
        raise ValueError("missing trusted replay run identity")
    if lookup(index, name, identity, scope, scope_v2) != record:
        raise ValueError("verified replay record differs from these proof inputs")


def issue(root, name, identity, output, scope=None, scope_v2=None):
    commit = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    output.parent.mkdir(parents=True, exist_ok=True)
    record = {"version": 1, "proof": name, "key": identity, "commit": commit}
    if scope is not None:
        record["scope_key"] = scope
    if scope_v2 is not None:
        record["scope_key_v2"] = scope_v2
    output.write_bytes(canonical(record))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    select = commands.add_parser("select")
    select.add_argument("output", type=Path)
    vectors_cmd = commands.add_parser("vectors")
    vectors_cmd.add_argument("vectors", type=Path)
    vectors_cmd.add_argument("output", type=Path)
    verify_cmd = commands.add_parser("verify")
    verify_cmd.add_argument("index", type=Path)
    verify_cmd.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.unlink(missing_ok=True)
    if args.action == "vectors":
        files = sorted({name for names in VECTOR_FILES.values() for name in names})
        args.output.write_bytes(canonical({name: sha((args.vectors / name).read_bytes()) for name in files}))
        return
    if args.action == "select":
        try:
            index = select_index()
        except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as err:
            print(f"No verified Lean replay index is available: {err}")
            return
    else:
        index = verify_index(json.loads(args.index.read_bytes())) if args.index.is_file() else None
    if index:
        args.output.write_bytes(canonical(index))
        print(f"Loaded verified Lean checks from verifier run {index['run_id']}")


if __name__ == "__main__":
    main()

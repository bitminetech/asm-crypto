import Proofs.BlsFpCanonicalStandardEqual

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.ARM64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.ARM64.StandardCall.Ambient.bls_fp_canonical_standard.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.RISCV64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.RISCV64.StandardCall.Ambient.bls_fp_canonical_standard.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.X86_64.StandardCall.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.X86_64.StandardCall.Ambient.bls_fp_canonical_standard.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpCanonical.X86_64.ADX.Ambient.bls_fp_canonical_standard.requirements :=
  Crypto.BlsFpCanonical.X86_64.ADX.Ambient.bls_fp_canonical_standard.equal

open Crypto.BlsFpCanonical in
example (input : Crypto.BlsFpNeg.FieldElement)
    (valid : EthLib.Base.ByteOrder.ofLE input < Crypto.BlsFpNeg.modulus) :
    referenceBytes input =
      EthLib.Base.ByteOrder.toLE 48 (EthLib.Cryptography.Bls.Fp.val (decode input valid)) := by
  simp [referenceBytes, valid]

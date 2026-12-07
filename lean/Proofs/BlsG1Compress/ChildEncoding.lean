import Proofs.BlsG1Compress.Encoding

namespace Crypto.BlsG1Compress

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open Crypto.BlsG1Neg (Point)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Montgomery (Limbs)

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b equal
  have limbs : a.limbs = b.limbs := Limbs.val_injective equal
  cases a
  cases b
  cases limbs
  rfl

private theorem canonical_decode (w : FieldElement) (a : Fp) (same : ofLE w = fromFp a)
    (valid : ofLE w < modulus) : Crypto.BlsFpCanonical.decode w valid = a := by
  apply fromFp_injective
  unfold Crypto.BlsFpCanonical.decode fromFp
  rw [Limbs.val_ofNat, Nat.mod_eq_of_lt]
  · exact same
  · exact valid.trans (by decide +kernel : modulus < 2 ^ (32 * 12))

private theorem zero_representation : fromFp (0 : Fp) = 0 := by decide +kernel

theorem infinity_agrees (p : Point) (valid : Crypto.BlsG1Neg.Valid p) :
    (Crypto.BlsG1Affine.decode p).isInfinity = decide (ofLE p.z = 0) := by
  have zero := fromFp_toFp (ofLE p.z)
  rw [Nat.mod_eq_of_lt valid.2.2] at zero
  change (toFp (ofLE p.z)).isZero = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Fp.isZero_iff]
  constructor
  · intro eq
    rw [eq, zero_representation] at zero
    exact zero.symm
  · intro eq
    apply fromFp_injective
    rw [zero, eq, zero_representation]

theorem affine_words (p : Point) (x y : FieldElement)
    (matched : (ofLE x, ofLE y) = Crypto.BlsG1Affine.reference p) :
    Crypto.BlsFpNeg.Valid x ∧ Crypto.BlsFpNeg.Valid y ∧
      Crypto.BlsFpToBytes.reference x =
        (fieldBytes (Crypto.BlsG1Affine.decode p).toAffine.1).toList ∧
      Crypto.BlsFpSignBit.reference y =
        BitVec.ofNat 64 (Fp.signBit (Crypto.BlsG1Affine.decode p).toAffine.2).toNat := by
  let pair := (Crypto.BlsG1Affine.decode p).toAffine
  have hx : ofLE x = fromFp pair.1 := congrArg Prod.fst matched
  have hy : ofLE y = fromFp pair.2 := congrArg Prod.snd matched
  have cx : ofLE x < modulus := hx.symm ▸ pair.1.lt
  have cy : ofLE y < modulus := hy.symm ▸ pair.2.lt
  refine ⟨cx, cy, ?_, ?_⟩
  · unfold Crypto.BlsFpToBytes.reference
    rw [dif_pos cx, canonical_decode x pair.1 hx cx]
    rfl
  · unfold Crypto.BlsFpSignBit.reference
    rw [dif_pos cy, canonical_decode y pair.2 hy cy]

end Crypto.BlsG1Compress

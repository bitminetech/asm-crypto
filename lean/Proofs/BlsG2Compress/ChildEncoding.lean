import Proofs.BlsG2Compress.Encoding
import Proofs.BlsFp6Mul.EthLibAdapter
import Reference.BlsFpToBytes
import Reference.BlsFp2SignBit
import EthLib.Cryptography.Proofs.Bls.FpZMod

namespace Crypto.BlsG2Compress

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Neg (Point ValidCoordinate)
open Crypto.BlsFp6Mul (fromFp fromFp2 toFp fromFp_toFp)
open Crypto.BlsFp6MulV (representative)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Montgomery (Limbs)

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b eq
  have limbs : a.limbs = b.limbs := Limbs.val_injective eq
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

private theorem coordinate_zero (w : FieldElement) (valid : Crypto.BlsFpNeg.Valid w) :
    (toFp (ofLE w)).isZero = true ↔ ofLE w = 0 := by
  have residue := fromFp_toFp (ofLE w)
  rw [Nat.mod_eq_of_lt valid] at residue
  have zero : fromFp (0 : Fp) = 0 := by decide +kernel
  rw [Fp.isZero_iff]
  constructor
  · intro eq
    rw [eq, zero] at residue
    exact residue.symm
  · intro eq
    apply fromFp_injective
    rw [residue, eq, zero]

theorem infinity_agrees (p : Point) (valid : Crypto.BlsG2Neg.Valid p) :
    (Crypto.BlsG2Affine.decode p).isInfinity = decide (ofLE p.z.c0 = 0 ∧ ofLE p.z.c1 = 0) := by
  apply Bool.eq_iff_iff.mpr
  change ((toFp (ofLE p.z.c0)).isZero && (toFp (ofLE p.z.c1)).isZero) = true ↔ _
  rw [Bool.and_eq_true, coordinate_zero p.z.c0 valid.2.2.1, coordinate_zero p.z.c1 valid.2.2.2,
    decide_eq_true_eq]

private theorem field_encoding (w : FieldElement) (a : Fp) (same : ofLE w = fromFp a) :
    Crypto.BlsFpToBytes.reference w = (fieldBytes a).toList := by
  have valid : ofLE w < modulus := same.symm ▸ a.lt
  unfold Crypto.BlsFpToBytes.reference
  rw [dif_pos valid, canonical_decode w a same valid]
  rfl

theorem affine_components (p : Point) (x y : Element)
    (matched : (representative x, representative y) = Crypto.BlsG2Affine.reference p) :
    let a := (Crypto.BlsG2Affine.decode p).toAffine
    ValidCoordinate x ∧ ValidCoordinate y ∧
      Crypto.BlsFpToBytes.reference x.c1 = (fieldBytes a.1.c1).toList ∧
      Crypto.BlsFpToBytes.reference x.c0 = (fieldBytes a.1.c0).toList ∧
      Crypto.BlsFp2SignBit.reference y.c0 y.c1 = BitVec.ofNat 64 (Fp2.signBit a.2).toNat := by
  let a := (Crypto.BlsG2Affine.decode p).toAffine
  have x0 : ofLE x.c0 = fromFp a.1.c0 := congrArg (fun z => z.1.1) matched
  have x1 : ofLE x.c1 = fromFp a.1.c1 := congrArg (fun z => z.1.2) matched
  have y0 : ofLE y.c0 = fromFp a.2.c0 := congrArg (fun z => z.2.1) matched
  have y1 : ofLE y.c1 = fromFp a.2.c1 := congrArg (fun z => z.2.2) matched
  have cx0 : ofLE x.c0 < modulus := x0.symm ▸ a.1.c0.lt
  have cx1 : ofLE x.c1 < modulus := x1.symm ▸ a.1.c1.lt
  have cy0 : ofLE y.c0 < modulus := y0.symm ▸ a.2.c0.lt
  have cy1 : ofLE y.c1 < modulus := y1.symm ▸ a.2.c1.lt
  refine ⟨⟨cx0, cx1⟩, ⟨cy0, cy1⟩, field_encoding x.c1 _ x1, field_encoding x.c0 _ x0, ?_⟩
  unfold Crypto.BlsFp2SignBit.reference
  rw [dif_pos cy0, dif_pos cy1, canonical_decode y.c0 _ y0 cy0, canonical_decode y.c1 _ y1 cy1]

end Crypto.BlsG2Compress

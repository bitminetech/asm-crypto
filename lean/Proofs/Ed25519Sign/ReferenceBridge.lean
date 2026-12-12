import Reference.Ed25519SignRFC
import Reference.Ed25519ScalarMulRFC
import Reference.Ed25519ScalarReduceRFC
import Proofs.Ed25519Hash.ReferenceBridge

namespace Crypto.Ed25519.Sign

open Crypto.Reference
open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.P256.ModMul (radix referenceValue)
open ScalarAdd (order)
open Ed25519SignRFC (Scalar Signature encodeMultiple)

set_option maxHeartbeats 1000000

def montgomeryR2 : Scalar := toLE 32 (radix ^ 2 % order)

theorem order_positive : 0 < order := by decide +kernel

private theorem order_fits : order < 256 ^ 32 := by decide +kernel

private theorem mod_encode (n : Nat) : ofLE (toLE 32 (n % order)) = n % order := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ order_positive).trans order_fits)]

private theorem inverse : (radix : ZMod order) * (radix.gcdA order : ZMod order) = 1 := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by decide +kernel)

private theorem cast_montgomery (a b : Nat) :
    (referenceValue order a b : ZMod order) =
      (a : ZMod order) * (b : ZMod order) * (radix.gcdA order : ZMod order) := by
  let product : Int := (a : Int) * (b : Int) * radix.gcdA order
  have nonnegative : 0 ≤ product % (order : Int) :=
    Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt order_positive)
  change (((product % (order : Int)).toNat : Nat) : ZMod order) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nonnegative]
  have congruent : ((product % (order : Int) : Int) : ZMod order) = (product : ZMod order) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod _ _)
  rw [congruent]
  simp [product]

private theorem cast_mod (n : Nat) : ((n % order : Nat) : ZMod order) = (n : ZMod order) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)

theorem r2_value : ofLE montgomeryR2 = radix ^ 2 % order := mod_encode _

theorem r2_reduced : ofLE montgomeryR2 < order := by
  rw [r2_value]
  exact Nat.mod_lt _ order_positive

theorem reduced_hash (digest : Vector UInt8 64) :
    ofLE (ScalarReduce.reference digest) = ofLE digest % order := mod_encode _

/-- The ordinary scalar product from two Montgomery calls and the linked R² value. -/
theorem multiply (a k : Scalar) :
    ofLE (ScalarMul.rfcMontgomery (ScalarMul.rfcMontgomery a k) montgomeryR2) =
      (ofLE a * ofLE k) % order := by
  rw [ScalarMul.rfcMontgomery_value, ScalarMul.rfcMontgomery_value, r2_value]
  have bound : referenceValue order (referenceValue order (ofLE a) (ofLE k))
      (radix ^ 2 % order) < order := ScalarReduce.montgomeryBound _ _
  have castEqual :
      (referenceValue order (referenceValue order (ofLE a) (ofLE k))
        (radix ^ 2 % order) : ZMod order) = ((ofLE a * ofLE k : Nat) : ZMod order) := by
    simp only [cast_montgomery, cast_mod, Nat.cast_mul, Nat.cast_pow]
    calc
      _ = (ofLE a : ZMod order) * (ofLE k : ZMod order) *
          ((radix : ZMod order) * (radix.gcdA order : ZMod order)) ^ 2 := by ring
      _ = _ := by rw [inverse, one_pow, mul_one]
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 castEqual
  simpa only [Nat.mod_eq_of_lt bound] using h

attribute [local irreducible] PointEncode.affine PointMul.normalize PointDouble.fromBytes

set_option maxHeartbeats 500000 in
private theorem affine_value (point : PointEncode.PointBytes) (valid : PointEncode.WellFormed point) :
    PointEncode.affine point = ((PointMul.normalize point valid).x.val,
      (PointMul.normalize point valid).y.val) := by
  have formed : (PointDouble.fromBytes point).WellFormed := (PointDouble.formed_iff point).mp valid
  have cast := PointDouble.cast_affine point formed.1
  let xy := PointEncode.affine point
  have fits (i : Fin 4) : PointEncode.residue point i *
        (PointEncode.residue point 2 ^ (PointEncode.prime - 2) % PointEncode.prime) % PointEncode.prime < PointEncode.prime :=
    Nat.mod_lt _ (by decide)
  have hx : xy.1 < PointEncode.prime := by unfold xy PointEncode.affine; exact fits 0
  have hy : xy.2 < PointEncode.prime := by unfold xy PointEncode.affine; exact fits 1
  have xeq : (xy.1 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.1).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.1.val) cast
  have yeq : (xy.2 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.2).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.2.val) cast
  unfold PointMul.normalize
  change xy = (((PointDouble.fromBytes point).affine.1).val, ((PointDouble.fromBytes point).affine.2).val)
  exact Prod.ext ((ZMod.val_natCast_of_lt hx).symm.trans xeq)
    ((ZMod.val_natCast_of_lt hy).symm.trans yeq)

theorem point_encoding (scalar : Scalar) (result : PointEncode.PointBytes)
    (multiplied : PointMul.Result scalar PublicKey.basePointBytes result
      PublicKey.basePointBytes_formed) :
    PointEncode.reference result = (0, encodeMultiple scalar) := by
  obtain ⟨formed, product⟩ := multiplied
  rw [Ed25519SignRFC.encodeMultiple_group]
  unfold PointEncode.reference
  rw [affine_value result formed, product]

theorem combine (a : Scalar) (rDigest kDigest : Vector UInt8 64) :
    ScalarAdd.rfcAdd (ScalarReduce.reference rDigest)
      (ScalarMul.rfcMontgomery (ScalarMul.rfcMontgomery a (ScalarReduce.reference kDigest))
        montgomeryR2) =
      toLE 32 ((ofLE rDigest % order + (ofLE kDigest % order) * ofLE a) % order) := by
  unfold ScalarAdd.rfcAdd
  rw [multiply, reduced_hash, reduced_hash, Nat.add_mod_mod, Nat.mul_comm (ofLE a)]

attribute [local irreducible] Ed25519HashRFC.reference Ed25519SignRFC.encodeMultiple
  Ed25519ExpandRFC.reference ScalarMul.rfcMontgomery ofLE toLE

/-- The exact byte result from the RFC child operations in signing order. -/
theorem signature_composition (seed : Scalar) (message : ByteArray) :
    let (a, noncePrefix) := Ed25519ExpandRFC.reference seed
    let publicKey := encodeMultiple a
    let nonceDigest := (Ed25519HashRFC.reference ⟨noncePrefix.toArray⟩ message).2
    let r := ScalarReduce.reference nonceDigest
    let encodedR := encodeMultiple r
    let challengeDigest := (Ed25519HashRFC.reference ⟨(encodedR ++ publicKey).toArray⟩ message).2
    let k := ScalarReduce.reference challengeDigest
    let t := ScalarMul.rfcMontgomery a k
    let s := ScalarAdd.rfcAdd r (ScalarMul.rfcMontgomery t montgomeryR2)
    (0, encodedR ++ s) = Ed25519SignRFC.reference seed message := by
  dsimp only [Ed25519SignRFC.reference]
  rw [combine]
  rfl

#print axioms multiply
#print axioms point_encoding
#print axioms signature_composition

end Crypto.Ed25519.Sign

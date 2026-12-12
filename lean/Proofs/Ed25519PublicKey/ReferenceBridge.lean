import Models.Ed25519PublicKeyEntryImage
import Proofs.Ed25519Expand.ReferenceBridge
import Proofs.Ed25519PointMul.Reference
import Proofs.Ed25519PublicKey.LiteralPool

namespace Crypto.Ed25519.PublicKey

open PointEncode (PointBytes WellFormed prime)

/-- The RFC 8032 §5.1 base point in the linked extended coordinate layout. -/
def basePointBytes : PointBytes :=
  linkedBasePoint.x ++ linkedBasePoint.y ++ linkedBasePoint.z ++ linkedBasePoint.t

set_option maxRecDepth 8192 in
theorem basePointBytes_literal : basePointBytes.toArray = EntryImage.basePointLiteral := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem basePointBytes_fields : (PointEncode.fields basePointBytes).point = basePoint := by
  decide +kernel

private theorem formed_with_unit_z (p : PointBytes)
    (z : PointEncode.residue p 2 = 1)
    (curve : ((PointEncode.residue p 1 % prime) ^ 2 + prime -
        (PointEncode.residue p 0 % prime) ^ 2 % prime) % prime =
      (1 + PointDouble.coefficientNat * (PointEncode.residue p 0 % prime) ^ 2 *
        (PointEncode.residue p 1 % prime) ^ 2) % prime)
    (product : (PointEncode.residue p 0 % prime) * (PointEncode.residue p 1 % prime) %
      prime = PointEncode.residue p 3 % prime) :
    WellFormed p := by
  have oneMod : (1 : Nat) % prime = 1 := by decide
  have reciprocal : PointEncode.residue p 2 ^ (prime - 2) % prime = 1 :=
    (congrArg (fun n : Nat => n % prime) ((congrArg (· ^ (prime - 2)) z).trans (one_pow _))).trans oneMod
  have coord (i : Fin 4) :
      PointEncode.residue p i * (PointEncode.residue p 2 ^ (prime - 2) % prime) % prime =
        PointEncode.residue p i % prime :=
    (congrArg (fun n => PointEncode.residue p i * n % prime) reciprocal).trans
      (congrArg (· % prime) (Nat.mul_one _))
  change PointEncode.residue p 2 ≠ 0 ∧ _
  refine ⟨z ▸ (show (1 : Nat) ≠ 0 by decide), ?_, ?_⟩
  · rw [coord 0, coord 1]
    exact curve
  · rw [coord 0, coord 1, coord 3]
    exact product

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem basePointBytes_formed : WellFormed basePointBytes :=
  formed_with_unit_z basePointBytes (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- RFC 8032 §5.1.5 with the upstream SHA-512 from the expansion specification. -/
def rfcPublicKey (seed : Vector UInt8 32) : Vector UInt8 32 :=
  let expanded := Crypto.Reference.Ed25519ExpandRFC.reference seed
  let result := PointMul.reference expanded.1 basePointBytes basePointBytes_formed
  PointEncode.encodeAffine result.x.val result.y.val


/-- The exact integer passed to `[a]B`, connecting the RFC expansion to the
proved machine clamping operator and the pinned upstream SHA-512. -/
theorem rfc_scalar (seed : Vector UInt8 32) :
    EthLib.Base.ByteOrder.ofLE (Crypto.Reference.Ed25519ExpandRFC.reference seed).1 =
      pruneScalar (Crypto.Reference.SHA512Block.hashSeed seed) := by
  rw [Crypto.Ed25519.Expand.rfc_agrees, prunedBytes_value]

attribute [local irreducible] PointEncode.affine PointMul.normalize PointDouble.fromBytes

set_option maxHeartbeats 500000 in
private theorem affine_value (point : PointBytes) (valid : WellFormed point) :
    PointEncode.affine point = ((PointMul.normalize point valid).x.val,
      (PointMul.normalize point valid).y.val) := by
  have formed : (PointDouble.fromBytes point).WellFormed := (PointDouble.formed_iff point).mp valid
  have cast := PointDouble.cast_affine point formed.1
  let xy := PointEncode.affine point
  have fits (i : Fin 4) : PointEncode.residue point i *
        (PointEncode.residue point 2 ^ (prime - 2) % prime) % prime < prime :=
    Nat.mod_lt _ (by decide)
  have hx : xy.1 < prime := by unfold xy PointEncode.affine; exact fits 0
  have hy : xy.2 < prime := by unfold xy PointEncode.affine; exact fits 1
  have xeq : (xy.1 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.1).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.1.val) cast
  have yeq : (xy.2 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.2).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.2.val) cast
  unfold PointMul.normalize
  change xy = (((PointDouble.fromBytes point).affine.1).val, ((PointDouble.fromBytes point).affine.2).val)
  exact Prod.ext ((ZMod.val_natCast_of_lt hx).symm.trans xeq)
    ((ZMod.val_natCast_of_lt hy).symm.trans yeq)

theorem rfc_child_composition (seed : Vector UInt8 32) (scalar : Vector UInt8 32)
    (result : PointBytes)
    (expanded : scalar = (Crypto.Reference.Ed25519ExpandRFC.reference seed).1)
    (multiplied : PointMul.Result scalar basePointBytes result basePointBytes_formed) :
    PointEncode.reference result = (0, rfcPublicKey seed) := by
  obtain ⟨formed, product⟩ := multiplied
  unfold PointEncode.reference rfcPublicKey
  rw [affine_value result formed, product, expanded]

end Crypto.Ed25519.PublicKey

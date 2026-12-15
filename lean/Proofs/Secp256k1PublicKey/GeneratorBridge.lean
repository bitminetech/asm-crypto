import Proofs.Secp256k1PublicKey.Scalar
import Proofs.Secp256k1PublicKey.Compressed

namespace Crypto.Secp256k1.PublicKey
open EthLib.Cryptography.Secp256k1 (Fp Fn Point)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

private theorem accepted (scalar : Nat) (h : 0 < scalar ∧ scalar < order) :
    let q := PointMul.reference scalar generator
    ByteArray.mk (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩)).toArray =
      (Point.mul ⟨scalar, h.2⟩ Point.generator).encodeCompressed := by
  let k : Fn := ⟨scalar, h.2⟩
  have r := scalar_rep k
  have nz : Point.mul k Point.generator ≠ Point.infinity := by
    intro eq
    have group := Point.toPoint_mul k Point.isOnCurve_generator
    rw [eq, Point.toPoint_infinity] at group
    exact generator_nonzero h.1 h.2 group.symm
  cases he : Point.mul k Point.generator with
  | infinity => exact (nz he).elim
  | affine x y =>
    rw [he] at r
    have eq := congrArg (fun xy => ByteArray.mk (encode xy).toArray) (affine_reference r)
    exact eq.trans (encode_eq_ethlib x y)

theorem derive_eq_ethlib (scalar : Nat) :
    (derive scalar).map (fun bytes => ByteArray.mk bytes.toArray) = ethlibDerive scalar := by
  by_cases validKey : 0 < scalar ∧ scalar < order
  · rw [derive, if_pos (show valid scalar = true from decide_eq_true validKey),
      ethlibDerive, dif_pos validKey, Option.map_some]
    exact congrArg some (accepted scalar validKey)
  · rw [derive, if_neg (show ¬valid scalar = true from fun yes => validKey (of_decide_eq_true yes)),
      ethlibDerive, dif_neg validKey]
    rfl

theorem reference_eq_ethlib (privateKey : Vector UInt8 32) :
    (reference privateKey).map (fun bytes => ByteArray.mk bytes.toArray) = ethlibReference privateKey :=
  derive_eq_ethlib (EthLib.Base.ByteOrder.ofBE privateKey.toList)

/-- Byte-level output relation for the pinned upstream derivation. -/
def ethlibOutput (scalar : Nat) (read : Fin 33 → BitVec 8) (unchanged : Prop) : Prop :=
  match ethlibDerive scalar with
  | none => unchanged
  | some encoded => ∃ bytes : Vector UInt8 33, ByteArray.mk bytes.toArray = encoded ∧
      ∀ i, read i = (bytes.get i).toBitVec

theorem ethlibOutput_of_local (scalar : Nat) (read : Fin 33 → BitVec 8) (unchanged : Prop)
    (localOutput : match derive scalar with
      | none => unchanged
      | some bytes => ∀ i, read i = (bytes.get i).toBitVec) :
    ethlibOutput scalar read unchanged := by
  have bridge := derive_eq_ethlib scalar
  cases h : derive scalar with
  | none =>
    rw [h] at bridge localOutput
    simp only [Option.map_none] at bridge
    unfold ethlibOutput
    rw [← bridge]
    exact localOutput
  | some bytes =>
    rw [h] at bridge localOutput
    simp only [Option.map_some] at bridge
    unfold ethlibOutput
    rw [← bridge]
    exact ⟨bytes, rfl, localOutput⟩

end Crypto.Secp256k1.PublicKey

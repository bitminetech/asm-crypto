import Proofs.P256PublicKey.EthLibScalar
import Proofs.P256PublicKey.EthLibEncoding

namespace Crypto.P256.PublicKey

open EthLib.Cryptography.Secp256r1 (Fn Montgomery Point)

private theorem accepted_value (scalar : Nat) (h : 0 < scalar ∧ scalar < Fn.modulus)
    (q : PointMul.Point) (finite : Montgomery.toFin q.z ≠ 0)
    (point : ethlibPointFromHomogeneous ⟨q.x, q.y, q.z⟩ =
      Point.mul ⟨scalar, h.2⟩ Point.generator) :
    some (ByteArray.mk (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩)).toArray) =
      some ((Point.mul ⟨scalar, h.2⟩ Point.generator).encodeUncompressed) :=
  congrArg some ((finite_encoding_eq_ethlib ⟨q.x, q.y, q.z⟩ finite).trans
    (congrArg Point.encodeUncompressed point))

/-- Once local scalar multiplication is identified with EthLib's point and is finite,
    the accepted public-key outputs agree. Both remaining premises are explicit. -/
theorem accepted_eq_ethlib (scalar : Nat) (accepted : valid scalar = true)
    (finite : Montgomery.toFin (PointMul.reference scalar generator).z ≠ 0)
    (point : ethlibPointFromHomogeneous
      ⟨(PointMul.reference scalar generator).x, (PointMul.reference scalar generator).y,
       (PointMul.reference scalar generator).z⟩ =
      Point.mul ⟨scalar, ((valid_iff_ethlib scalar).mp accepted).2⟩ Point.generator) :
    (derive scalar).map (fun bytes => ByteArray.mk bytes.toArray) = ethlibDerive scalar := by
  have h := (valid_iff_ethlib scalar).mp accepted
  rw [derive, accepted]
  simp only [if_true, Option.map_some]
  rw [ethlibDerive, dif_pos h]
  exact accepted_value scalar h (PointMul.reference scalar generator) finite point

end Crypto.P256.PublicKey

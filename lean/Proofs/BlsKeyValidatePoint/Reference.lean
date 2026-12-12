import Reference.BlsKeyValidatePoint
import Proofs.BlsG1Decode.Reference
import Proofs.BlsG1Compress.ChildEncoding

namespace Crypto.BlsKeyValidatePoint

open BlsFpNeg (FieldElement)
open BlsG1Neg (Point)
open BlsG1Uncompress (encodePoint)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Base.ByteOrder (ofLE)

def finite (point : Point) : Bool := decide (ofLE point.z ≠ 0)

theorem finite_agrees (p : G1 Fp) : finite (encodePoint p) = !p.isInfinity := by
  have zero := BlsG1Compress.infinity_agrees (encodePoint p) (BlsG1Decode.canonical p)
  change (BlsG1Affine.decode (encodePoint p)).isInfinity = _ at zero
  have decode : BlsG1Affine.decode (encodePoint p) = p := BlsG1Decode.decode_encode p
  rw [decode] at zero
  simp [finite, zero]

theorem reference_compose (bytes : FieldElement) :
    reference bytes =
      ((BlsG1Uncompress.reference bytes).filter finite).filter BlsG1InSubgroup.reference := by
  unfold reference G1.keyValidatePoint BlsG1Uncompress.reference
  cases read : G1.uncompress bytes with
  | error err => rfl
  | ok p =>
    cases infinity : p.isInfinity <;> cases member : p.inSubgroup <;>
      simp [Option.filter_some, infinity, member, finite_agrees, BlsG1InSubgroup.reference,
        BlsG1Decode.decode_encode, Except.toOption, bind, Except.bind,
        pure, Except.pure]

end Crypto.BlsKeyValidatePoint

import Reference.P256PublicKey
import Reference.P256PublicKeyEthLib

namespace Crypto.P256.PublicKey

open EthLib.Cryptography.Secp256r1 (Fp Point)
open EthLib.Base.ByteOrder (toBE)

private theorem concat_encoding (x y : Vector UInt8 32) :
    ByteArray.mk (((#v[4] : Vector UInt8 1) ++ x ++ y).toArray) =
      (ByteArray.mk #[4] ++ ByteArray.mk x.toArray ++ ByteArray.mk y.toArray) := by
  apply ByteArray.ext
  simp only [Vector.toArray_append, ByteArray.data_append]

/-- The local 65-byte encoding agrees with EthLib's SEC 1 encoding for affine points. -/
theorem encode_eq_ethlib (x y : Fp) :
    ByteArray.mk (encode (x.val, y.val)).toArray = (Point.affine x y).encodeUncompressed := by
  change ByteArray.mk (((#v[4] : Vector UInt8 1) ++ toBE 32 x.val ++ toBE 32 y.val).toArray) =
    (ByteArray.mk #[4] ++ ByteArray.mk (toBE 32 x.val).toArray ++ ByteArray.mk (toBE 32 y.val).toArray)
  exact concat_encoding _ _

/-- Interpret homogeneous Montgomery coordinates as an EthLib curve point. -/
def ethlibPointFromHomogeneous (p : PointAffine.Point) : Point :=
  let z := EthLib.Cryptography.Secp256r1.Montgomery.toFin p.z
  if z = 0 then Point.infinity else
    Point.affine (EthLib.Cryptography.Secp256r1.Montgomery.toFin p.x * Fp.inv z)
      (EthLib.Cryptography.Secp256r1.Montgomery.toFin p.y * Fp.inv z)

/-- An interpretation equal to a finite EthLib point has a nonzero projective Z. -/
theorem finite_of_point_ne_infinity (p : PointAffine.Point) {q : Point}
    (same : ethlibPointFromHomogeneous p = q) (finite : q ≠ Point.infinity) :
    EthLib.Cryptography.Secp256r1.Montgomery.toFin p.z ≠ 0 := by
  intro zero
  apply finite
  rw [← same]
  simp [ethlibPointFromHomogeneous, zero]

/-- Finite homogeneous coordinates serialize as their EthLib affine point. -/
theorem finite_encoding_eq_ethlib (p : PointAffine.Point)
    (finite : EthLib.Cryptography.Secp256r1.Montgomery.toFin p.z ≠ 0) :
    ByteArray.mk (encode (PointAffine.reference p)).toArray =
      (ethlibPointFromHomogeneous p).encodeUncompressed := by
  simp only [ethlibPointFromHomogeneous, finite, if_false, PointAffine.reference]
  exact encode_eq_ethlib _ _

end Crypto.P256.PublicKey

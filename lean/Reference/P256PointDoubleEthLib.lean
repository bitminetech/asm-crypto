import Reference.P256PointDouble
import Reference.P256PointAffineEthLib

namespace Crypto.P256.PointDouble

open EthLib.Cryptography.Secp256r1 (Montgomery)

/-- The homogeneous coordinates use the same abstraction as point-to-affine. -/
def affineInput (p : Point Montgomery) : Crypto.P256.PointAffine.Point :=
  ⟨p.x, p.y, p.z⟩

/-- Interpret a projective input as an EthLib point, including infinity. -/
def ethlibPoint (p : Point Montgomery) : EthLib.Cryptography.Secp256r1.Point :=
  Crypto.P256.PointAffine.ethlibPoint (affineInput p)

/-- The curve-membership premise of the mathematical doubling contract.
    The native byte-level theorem has its own, broader input contract. -/
def validPoint (p : Point Montgomery) : Prop :=
  EthLib.Cryptography.ShortWeierstrass.Point.isOnCurve (ethlibPoint p) = true

theorem ethlibPoint_infinity (p : Point Montgomery) (h : Montgomery.toFin p.z = 0) :
    ethlibPoint p = .infinity :=
  Crypto.P256.PointAffine.ethlibPoint_infinity (affineInput p) h

theorem infinity_valid (p : Point Montgomery) (h : Montgomery.toFin p.z = 0) :
    validPoint p := by
  simp [validPoint, ethlibPoint_infinity p h,
    EthLib.Cryptography.ShortWeierstrass.Point.isOnCurve]

theorem ethlibPoint_affine (p : Point Montgomery) (h : Montgomery.toFin p.z ≠ 0) :
    ethlibPoint p = .affine (Montgomery.toFin p.x * EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin p.z))
      (Montgomery.toFin p.y * EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin p.z)) :=
  Crypto.P256.PointAffine.ethlibPoint_affine (affineInput p) h

/-- For finite inputs the validity premise is exactly the upstream curve equation. -/
theorem validPoint_iff_curve_equation (p : Point Montgomery)
    (h : Montgomery.toFin p.z ≠ 0) :
    validPoint p ↔
      let x := Montgomery.toFin p.x * EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin p.z)
      let y := Montgomery.toFin p.y * EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin p.z)
      y * y = EthLib.Cryptography.ShortWeierstrass.Point.rhs x := by
  simp [validPoint, ethlibPoint_affine p h,
    EthLib.Cryptography.ShortWeierstrass.Point.isOnCurve]

end Crypto.P256.PointDouble

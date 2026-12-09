import Reference.P256PointAffine
import EthLib.Cryptography.Secp256r1.Curve

namespace Crypto.P256.PointAffine

open EthLib.Cryptography.Secp256r1 (Fp Montgomery)

/-- Interpret homogeneous coordinates in EthLib's point type. Curve membership is
    deliberately not assumed: this routine accepts every canonical field triple. -/
def ethlibPoint (p : Point) : EthLib.Cryptography.Secp256r1.Point :=
  let z := Montgomery.toFin p.z
  if z = 0 then .infinity else
    .affine (Montgomery.toFin p.x * Fp.inv z) (Montgomery.toFin p.y * Fp.inv z)

/-- Encode infinity as zero, and affine points by canonical field representatives.
    This map is not injective on off-curve points. -/
def ethlibPair : EthLib.Cryptography.Secp256r1.Point → Nat × Nat
  | .infinity => (0, 0)
  | .affine x y => (x.val, y.val)

theorem reference_eq_ethlibPair (p : Point) : reference p = ethlibPair (ethlibPoint p) := by
  by_cases h : Montgomery.toFin p.z = 0
  · have invZero : Fp.inv 0 = 0 := by decide +kernel
    simp [reference, ethlibPoint, ethlibPair, h, invZero]
    constructor <;> exact Fin.mul_zero _
  · simp [reference, ethlibPoint, ethlibPair, h]

/-- Zero homogeneous denominator denotes EthLib infinity. -/
theorem ethlibPoint_infinity (p : Point) (h : Montgomery.toFin p.z = 0) :
    ethlibPoint p = .infinity := by
  simp [ethlibPoint, h]

/-- For a nonzero denominator the abstraction is exactly the homogeneous
    affine interpretation; no curve-membership assumption is made. -/
theorem ethlibPoint_affine (p : Point) (h : Montgomery.toFin p.z ≠ 0) :
    ethlibPoint p = .affine (Montgomery.toFin p.x * Fp.inv (Montgomery.toFin p.z))
      (Montgomery.toFin p.y * Fp.inv (Montgomery.toFin p.z)) := by
  simp [ethlibPoint, h]

theorem reference_infinity (p : Point) (h : Montgomery.toFin p.z = 0) :
    reference p = (0, 0) := by
  rw [reference_eq_ethlibPair, ethlibPoint_infinity p h]
  rfl

end Crypto.P256.PointAffine

import Proofs.P256PointMul.JacobianPort
import Proofs.P256PointMul.Closure

namespace Crypto.P256.PointMul
open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Fn Montgomery)

private theorem toZ_eq (x : Fp) : Jacobian.toZ x = Fp.toZMod x :=
  ZMod.natCast_zmod_val (Fp.toZMod x)

private theorem toZ_a : Jacobian.toZ (Secp256r1.a : Fp) = Fp.toZMod Secp256r1.a := toZ_eq _
private theorem two_ne_zero : (2 : ZMod Fp.modulus) ≠ 0 := by decide +kernel

/-- Full 256-bit-domain agreement with the pinned upstream operational reference. -/
theorem reference_eq_ethlib_mulBits (scalar : Nat) (base : Point)
    (hb : PointAdd.validPoint base) (hs : scalar < 2^256) :
    PointAdd.ethlibPoint (reference scalar base) =
      Secp256r1.Point.mulBits 256 scalar (PointAdd.ethlibPoint base) := by
  apply (ShortWeierstrass.Point.toPoint_inj embedding ?_ ?_).mp
  · change toGroup (reference scalar base) = _
    rw [toGroup_reference_mod scalar base hb, Nat.mod_eq_of_lt hs]
    change _ = ShortWeierstrass.Point.toPoint _ _ Fp.toZMod
      (ShortWeierstrass.Point.mulBits id Fin.inverse id Secp256r1.a 256 scalar (PointAdd.ethlibPoint base))
    symm
    exact ShortWeierstrass.Point.toPoint_mulBits embedding toZ_eq
      ShortWeierstrass.Point.Representation.fin toZ_a two_ne_zero 256 scalar hb.1 hs
  · exact (reference_preserves_valid scalar base hb).1
  · exact ShortWeierstrass.Point.isOnCurve_mulBits embedding toZ_eq
      ShortWeierstrass.Point.Representation.fin toZ_a two_ne_zero 256 scalar hb.1

/-- EthLib `Point.mul` uses the same full-width loop at the scalar field value. -/
theorem reference_eq_ethlib_mul (scalar : Fn) (base : Point)
    (hb : PointAdd.validPoint base) :
    PointAdd.ethlibPoint (reference scalar.val base) =
      Secp256r1.Point.mul scalar (PointAdd.ethlibPoint base) := by
  exact reference_eq_ethlib_mulBits scalar.val base hb (Nat.lt_trans scalar.isLt (by decide +kernel))
end Crypto.P256.PointMul

import Proofs.Secp256k1Sign.Arithmetic
import Proofs.Secp256k1ECDH.Agreement
import Reference.Secp256k1Verify

namespace Crypto.Secp256k1.Verify

open EthLib.Cryptography.Secp256k1 (Fn Fp Point valid_scalar_ne_zero)
open Crypto.P256.ModMul (referenceValue radix)
open Sign (order R2 product_lt cast_product fermat lifted scaled unit)
open PublicKey (Rep v scale scale_ne)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def inverse (s : Nat) :=
  Crypto.P256.ModPow.referenceValue order (referenceValue order s R2) (order - 2)

def quotient (x w : Nat) :=
  let mul := referenceValue order
  mul (mul (mul x R2) w) 1

attribute [local irreducible] referenceValue Fn.inv Point.mul Point.mulAdd

theorem inverse_cast (s : Fn) :
    (inverse s.val : ZMod order) = (s.val : ZMod order)⁻¹ * radix := by
  unfold inverse
  rw [Crypto.P256.ModPow.referenceValue,Crypto.P256.ModPow.encodeMont,ZMod.natCast_mod,
    Nat.cast_mul,Nat.cast_pow,Crypto.P256.ModPow.decodeMont,cast_product,lifted,Nat.cast_one,
    mul_one,mul_assoc (s.val : ZMod order),unit,mul_one,fermat]

theorem quotient_eq (x s : Fn) :
    quotient x.val (inverse s.val) = (x * s.inv).val := by
  have cast (y : Fn) : (y.val : ZMod order) = Fn.toZMod y :=
    ZMod.natCast_zmod_val (Fn.toZMod y)
  have eq : (quotient x.val (inverse s.val) : ZMod order) =
      Fn.toZMod (x * s.inv) := by
    unfold quotient
    dsimp only
    rw [cast_product,Nat.cast_one,mul_one,cast_product,lifted,inverse_cast,scaled,mul_assoc,unit,mul_one,
      map_mul,Fn.toZMod_inv,cast x,cast s]
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (show quotient x.val (inverse s.val) < order from product_lt _ _)] at h
  exact h

def coord (p : PointMul.Point) := (PointAffine.reference ⟨p.x,p.y,p.z⟩).1

theorem zero_coord {p : PointMul.Point} (hz : v p.z = 0) : coord p = 0 := by
  have h : Fp.toZMod (PointAdd.field p.z) = 0 := (mul_eq_zero.mp hz).resolve_right scale_ne
  have z : PointAdd.field p.x * EthLib.Cryptography.Fin.inverse (PointAdd.field p.z) = 0 := by
    apply Fp.toZMod.injective
    rw [map_mul, ← Fp.inv_eq_inverse, Fp.toZMod_inv, h, inv_zero, mul_zero, map_zero]
  exact congrArg Fin.val z

/-- The sum may be infinity on invalid signatures. Only its Z coordinate
    is needed to show that affine conversion returns zero in that case. -/
theorem opposite {p q : PointMul.Point} {x y : Fp}
    (hp : Rep p (.affine x y)) (hq : Rep q (.affine x (-y))) :
    coord (PointAdd.reference p q) = 0 := by
  apply zero_coord
  rw [(PublicKey.addition_formula hp hq).zEq,map_neg,PublicKey.Distinct.Z]
  ring

def affineX : Point → Nat
  | .infinity => 0
  | .affine x _ => x.val

theorem sum_coord {p q : PointMul.Point} {a : Point} {u w : Fp}
    (hp : Rep p a) (hq : Rep q (.affine u w)) (ha : a.isOnCurve = true)
    (hb : (Point.affine u w).isOnCurve = true) :
    coord (PointAdd.reference p q) = affineX (a + .affine u w) := by
  by_cases zero : a + .affine u w = Point.infinity
  · rw [zero,affineX]
    cases a with
    | infinity => contradiction
    | affine x y =>
      change EthLib.Cryptography.ShortWeierstrass.Point.add _ _ = _ at zero
      by_cases h : x = u
      · subst u
        by_cases hw : w = -y
        · subst w
          exact opposite hp hq
        · simp only [EthLib.Cryptography.ShortWeierstrass.Point.add, ↓reduceIte,if_neg hw] at zero
          contradiction
      · simp only [EthLib.Cryptography.ShortWeierstrass.Point.add,if_neg h] at zero
        contradiction
  · have rep := PublicKey.add_rep hp hq ha hb zero
    cases eq : a + .affine u w with
    | infinity => exact (zero eq).elim
    | affine x y =>
      rw [eq] at rep
      exact congrArg Prod.fst (PublicKey.affine_reference rep)

def doubleProduct (a b : Nat) (q : PointMul.Point) :=
  coord (PointAdd.reference (PointMul.reference a PublicKey.generator) (PointMul.reference b q))

theorem doubleProduct_eq {x y : Fp} (onQ : (Point.affine x y).isOnCurve = true)
    (a b : Fn) (positive : 0 < b.val) :
    doubleProduct a.val b.val (LiftX.project x y) =
      affineX (Point.mul a Point.generator + Point.mul b (.affine x y)) := by
  have rep := ECDH.scalar_rep onQ b
  have onB := Point.isOnCurve_mul b onQ
  cases h : Point.mul b (.affine x y) with
  | infinity =>
    have eq := Point.toPoint_mul b onQ
    rw [h,Point.toPoint_infinity] at eq
    have nz : (Point.affine x y).toPoint ≠ 0 := fun t => by cases (Point.toPoint_eq_zero onQ).mp t
    exact (valid_scalar_ne_zero _ nz _ ⟨positive,b.isLt⟩ eq.symm).elim
  | affine u w =>
    rw [h] at rep onB
    exact sum_coord (PublicKey.scalar_rep a) rep (Point.isOnCurve_mul a Point.isOnCurve_generator) onB

end Crypto.Secp256k1.Verify

import Proofs.Secp256k1PublicKey.OrderPort
import Proofs.Secp256k1PublicKey.EthLibEncoding

namespace Crypto.Secp256k1.PublicKey

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1.PointAdd (Montgomery field)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

abbrev K := ZMod Fp.modulus

def radix : Fp := ⟨2^256 % Fp.modulus, Nat.mod_lt _ (by decide)⟩
def scale : K := Fp.toZMod (EthLib.Cryptography.Fin.inverse radix)
def v (x : Montgomery) : K := Fp.toZMod (field x) * scale

theorem scale_ne : scale ≠ 0 := by decide +kernel

theorem field_from (x : Fp) : field (PointAdd.fromField x) = x := by
  apply Fin.ext
  exact rawOfNat_val x.val (x.isLt.trans Fp.modulus_lt_two_pow)

theorem v_add (x y : Montgomery) :
    v (PointAdd.Montgomery.add x y) = v x + v y := by
  unfold v PointAdd.Montgomery.add
  rw [field_from, map_add, add_mul]

theorem v_sub (x y : Montgomery) :
    v (PointAdd.Montgomery.sub x y) = v x - v y := by
  unfold v PointAdd.Montgomery.sub
  rw [field_from, map_sub, sub_mul]

theorem v_mul (x y : Montgomery) :
    v (PointAdd.Montgomery.mul x y) = v x * v y := by
  unfold v PointAdd.Montgomery.mul
  rw [field_from, map_mul, map_mul]
  change Fp.toZMod (field x) * Fp.toZMod (field y) * scale * scale = _
  ring

theorem v_coefficient : v PointAdd.coefficient = 21 := by decide +kernel

theorem cubic_ne (x : K) : x^3 + 7 ≠ 0 := by
  let e := (Fp.modulus - 1) / 3
  have h : (-7 : K) ^ e ≠ 1 := by
    have cast : (-7 : K) = Fp.toZMod (-7) := by decide +kernel
    rw [cast, ← Fp.toZMod_pow _ e (by decide +kernel)]
    decide +kernel
  intro eq
  have hx : x ≠ 0 := by
    intro hz
    rw [hz] at eq
    exact (by decide +kernel : (0 : K)^3 + 7 ≠ 0) eq
  apply h
  rw [← eq_neg_of_add_eq_zero_left eq, ← pow_mul]
  apply mul_left_cancel₀ hx
  rw [mul_one, ← pow_succ', show 3 * e + 1 = Fp.modulus from by decide +kernel, ZMod.pow_card]

def Rep (p : PointMul.Point) : Point → Prop
  | .infinity => v p.x = 0 ∧ v p.z = 0 ∧ v p.y ≠ 0
  | .affine x y => v p.z ≠ 0 ∧ v p.x = Fp.toZMod x * v p.z ∧ v p.y = Fp.toZMod y * v p.z

theorem generator_rep : Rep generator Point.generator := by
  rw [Point.generator, Rep]
  decide +kernel

theorem infinity_rep : Rep PointMul.infinity .infinity := by
  rw [Rep]
  decide +kernel

theorem equation {x y : Fp} (h : (Point.affine x y).isOnCurve = true) :
    (Fp.toZMod y)^2 = (Fp.toZMod x)^3 + 7 := by
  simpa only [pow_two, pow_succ, pow_zero, one_mul] using (Point.isOnCurve_affine x y).mp h

theorem y_ne {x y : Fp} (h : (Point.affine x y).isOnCurve = true) :
    Fp.toZMod y ≠ 0 := by
  have e := equation h
  intro z
  exact cubic_ne _ (e.symm.trans (by rw [z, zero_pow (by decide)]))

end Crypto.Secp256k1.PublicKey

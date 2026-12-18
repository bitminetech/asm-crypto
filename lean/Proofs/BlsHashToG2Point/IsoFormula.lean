import Proofs.BlsHashToG2Point.IsoConstants

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

def xn (x : Fp2) := k13 * (x*x*x) + k12 * (x*x) + k11 * x + k10
def xd (x : Fp2) := x*x + k21*x + k20
def yn (x : Fp2) := k33 * (x*x*x) + k32 * (x*x) + k31 * x + k30
def yd (x : Fp2) := x*x*x + k42 * (x*x) + k41*x + k40

def nx (t x : Fp2) := 27*x^3 + 54*t*x^2 + 9*t^2*x - 19*t^3
def ny (t x : Fp2) := -(27*x^3) - 81*t*x^2 - 99*t^2*x - 47*t^3
def source (t x : Fp2) := 108*x^3 - 360*t^2*x - 253*t^3

theorem scale_x (x : Fp2) : 243 * xn x = nx shift x := by
  unfold xn nx
  linear_combination 27*x^3*x_cubic + 27*x^2*x_quadratic + 9*x*x_linear + x_constant

theorem scale_y (x : Fp2) : 729 * yn x = ny shift x := by
  unfold yn ny
  linear_combination 27*x^3*y_cubic + 27*x^2*y_quadratic + 9*x*y_linear + y_constant

theorem scale_source (x : Fp2) : 108 * (x^3 + Aprime*x + Bprime) = source shift x := by
  unfold source
  linear_combination 36*x*a_scale + b_scale

theorem xd_eq (x : Fp2) : xd x = (x+shift)^2 := by
  rw [xd,xd_linear,xd_constant]
  ring

theorem yd_eq (x : Fp2) : yd x = (x+shift)^3 := by
  rw [yd,yd_quadratic,yd_linear,yd_constant]
  ring

theorem identity (t x : Fp2) :
    source t x * ny t x ^ 2 = 4 * nx t x ^ 3 - 729^2 * t^3 * (x+t)^6 := by
  unfold source nx ny
  ring

theorem image_equation (x y : Fp2) (curve : y^2 = x^3 + Aprime*x + Bprime) :
    (y * yn x)^2 = (xn x)^3 + G2.bTwist * (x+shift)^6 := by
  have h := identity shift x
  rw [← scale_source,← curve,← scale_x,← scale_y] at h
  have scale : (108 : Fp2) * 729^2 ≠ 0 := by
    have two := BlsG2Mul.two_ne
    have three := BlsG2Mul.three_ne
    rw [show (108 : Fp2) = 2^2 * 3^3 by ring,show (729 : Fp2) = 3^6 by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three))
      (pow_ne_zero _ (pow_ne_zero _ three))
  apply mul_left_cancel₀ scale
  linear_combination h - 729^2 * (x+shift)^6 * twist_scale

#print axioms scale_x
#print axioms scale_y
#print axioms scale_source
#print axioms xd_eq
#print axioms yd_eq
#print axioms identity
#print axioms image_equation

end Crypto.BlsHashToG2Point

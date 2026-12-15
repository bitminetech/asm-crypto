import Proofs.Secp256k1PublicKey.CurvePort
namespace Crypto.Secp256k1.PublicKey.Distinct
variable {K : Type} [Field K]
set_option maxHeartbeats 4000000

def A (x t : K) := x^2 + 4*x*t + t^2
def B (b x t : K) := x*t^2 + t*x^2 - 4*b
def C (b x t : K) := -8*b^2+b*t^3+9*b*t^2*x+9*b*t*x^2+b*x^3+t^3*x^3
def D (b x t : K) := (x+t)^3+8*b

theorem c_ne_zero (b x t : K) (h2 : (2 : K) ≠ 0)
    (noRoot : ∀ r : K, r^3+b ≠ 0) : C b x t ≠ 0 := by
  intro hc
  by_cases ha : A x t = 0
  · have hb2 : B b x t ^ 2 = 0 := by
      dsimp [A, B, C] at *
      linear_combination (2*b*t+2*b*x+t^2*x^2)*ha - 2*hc
    have hb : B b x t = 0 := (eq_zero_of_pow_eq_zero hb2)
    apply noRoot ((x+t)/2)
    have hd : D b x t = 0 := by
      dsimp [A, B, D] at *
      linear_combination (x+t)*ha - 2*hb
    dsimp [D] at hd
    field_simp
    linear_combination hd
  · apply noRoot (B b x t / A x t)
    field_simp
    dsimp [A, B, C] at *
    linear_combination ((x+t)^3+8*b)*hc
def Z (b x y t w : K) :=
  (y+w)*(y*w+3*b) + (x*w+y*t)*(3*x*t)

theorem z_ne_zero (b x y t w : K) (h2 : (2 : K) ≠ 0)
    (noRoot : ∀ r : K, r^3+b ≠ 0) (hd : x ≠ t)
    (h1 : y^2 = x^3+b) (h2c : w^2 = t^3+b) :
    Z b x y t w ≠ 0 := by
  intro hz
  let u := 4*b+3*t*x^2+x^3
  let z := 4*b+t^3+3*t^2*x
  have line : u*w+z*y = 0 := by
    dsimp [u, z, Z] at *
    linear_combination hz - w*h1 - y*h2c
  have norm : (x-t)^3 * C b x t = 0 := by
    dsimp [u, z, C] at *
    linear_combination (u*w-z*y)*line - u^2*h2c + z^2*h1
  exact (mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hd)) (c_ne_zero b x t h2 noRoot)) norm

def X (b x y t w : K) := (x*w+y*t)*(y*w-3*b) - (y+w)*3*b*(x+t)
def Y (b x y t w : K) := (y*w-3*b)*(y*w+3*b) + (3*x*t)*3*b*(x+t)

theorem x_identity (b x y t w : K) (h1 : y^2 = x^3+b) (h2 : w^2 = t^3+b) :
    X b x y t w * (t-x)^2 = Z b x y t w * ((w-y)^2-(x+t)*(t-x)^2) := by
  dsimp [X, Y, Z]
  linear_combination (2*b*w - 3*b*y + 2*t^3*w + 3*t^2*w*x - 3*t^2*x*y - 3*t*w*x^2 + w^3 + w^2*y - w*y^2) * h1 + (-2*b*w + 3*b*y - 3*t^2*x*y - 3*t*w*x^2 + 3*t*x^2*y - w^2*y + w*x^3 + 3*x^3*y) * h2

theorem y_identity (b x y t w : K) (h1 : y^2 = x^3+b) (h2 : w^2 = t^3+b) :
    Y b x y t w * (t-x)^3 = Z b x y t w * ((w-y)*(x*(t-x)^2-((w-y)^2-(x+t)*(t-x)^2))-y*(t-x)^3) := by
  dsimp [X, Y, Z]
  linear_combination (-3*b^2 + 6*b*t^3 - 12*b*t^2*x + 2*b*w^2 + 5*b*w*y - 3*b*y^2 + 6*t^5*x - 9*t^4*x^2 + 2*t^3*w^2 + 2*t^3*w*y - 15*t^2*w^2*x + 6*t^2*w*x*y - 3*t^2*x*y^2 + 15*t*w^2*x^2 - 3*t*w*x^2*y - 2*w^4 + 2*w^2*y^2 - w*y^3) * h1 + (3*b^2 - 15*b*t^2*x + 27*b*t*x^2 + b*w^2 - 5*b*w*y - 6*b*x^3 + 3*t^2*w*x*y - 6*t^2*x^4 + 3*t*w^2*x^2 - 6*t*w*x^2*y + 9*t*x^5 + w^3*y - 2*w^2*x^3 - 2*w*x^3*y) * h2
theorem x_formula (b x y t w : K) (hd : t-x ≠ 0) (hz : Z b x y t w ≠ 0)
    (h1 : y^2 = x^3+b) (h2 : w^2 = t^3+b) :
    X b x y t w / Z b x y t w = ((w-y)/(t-x))^2-x-t := by
  have h := x_identity b x y t w h1 h2
  field_simp
  linear_combination h

theorem y_formula (b x y t w : K) (hd : t-x ≠ 0) (hz : Z b x y t w ≠ 0)
    (h1 : y^2 = x^3+b) (h2 : w^2 = t^3+b) :
    Y b x y t w / Z b x y t w = ((w-y)/(t-x))*(x-(((w-y)/(t-x))^2-x-t))-y := by
  have h := y_identity b x y t w h1 h2
  field_simp
  linear_combination h

end Crypto.Secp256k1.PublicKey.Distinct

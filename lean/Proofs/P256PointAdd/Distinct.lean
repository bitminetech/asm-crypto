import Proofs.P256PointAdd.EthLibBridge
namespace Crypto.P256.PointAdd.Distinct
variable {K : Type} [Field K]
set_option maxHeartbeats 4000000

def A (x t : K) := x^2 + 4*x*t + t^2 - 6
def B (b x t : K) := x*t^2 + t*x^2 + 3*x + 3*t - 4*b
def C (b x t : K) := -8*b^2+b*t^3+9*b*t^2*x+9*b*t*x^2+6*b*t+b*x^3+6*b*x+t^3*x^3-3*t^3*x-9*t^2*x^2-9*t^2-3*t*x^3-27*t*x-9*x^2+27
def D (b x t : K) := (x+t)^3-12*(x+t)+8*b

theorem c_ne_zero (b x t : K) (h2 : (2 : K) ≠ 0)
    (noRoot : ∀ r : K, r^3 - 3*r+b ≠ 0) : C b x t ≠ 0 := by
  intro hc
  by_cases ha : A x t = 0
  · have hb2 : B b x t ^ 2 = 0 := by
      dsimp [A, B, C] at *
      linear_combination (2*b*t+2*b*x+t^2*x^2-9)*ha - 2*hc
    have hb : B b x t = 0 := (pow_eq_zero hb2)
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
    linear_combination ((x+t)^3-12*(x+t)+8*b)*hc
def Z (b x y t w : K) :=
  (y+w)*(y*w-3*(x+t-b)) + (x*w+y*t)*(3*x*t-3)

theorem z_ne_zero (b x y t w : K) (h2 : (2 : K) ≠ 0)
    (noRoot : ∀ r : K, r^3-3*r+b ≠ 0) (hd : x ≠ t)
    (h1 : y^2 = x^3-3*x+b) (h2c : w^2 = t^3-3*t+b) :
    Z b x y t w ≠ 0 := by
  intro hz
  let u := 4*b+3*t*x^2-3*t+x^3-9*x
  let z := 4*b+t^3+3*t^2*x-9*t-3*x
  have line : u*w+z*y = 0 := by
    dsimp [u, z, Z] at *
    linear_combination hz - w*h1 - y*h2c
  have norm : (x-t)^3 * C b x t = 0 := by
    dsimp [u, z, C] at *
    linear_combination (u*w-z*y)*line - u^2*h2c + z^2*h1
  exact (mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hd)) (c_ne_zero b x t h2 noRoot)) norm

def X (b x y t w : K) := (x*w+y*t)*(y*w+3*(x+t-b)) - (y+w)*3*(b*(x+t)-3-x*t)
def Y (b x y t w : K) := (y*w+3*(x+t-b))*(y*w-3*(x+t-b)) + (3*x*t-3)*3*(b*(x+t)-3-x*t)

theorem x_identity (b x y t w : K) (h1 : y^2 = x^3-3*x+b) (h2 : w^2 = t^3-3*t+b) :
    X b x y t w * (t-x)^2 = Z b x y t w * ((w-y)^2-(x+t)*(t-x)^2) := by
  dsimp [X, Y, Z]
  linear_combination (2*b*w - 3*b*y + 2*t^3*w + 3*t^2*w*x - 3*t^2*x*y - 3*t*w*x^2 - 9*t*w + 6*t*y + w^3 + w^2*y + 3*w*x - w*y^2 + 3*x*y) * h1 + (-2*b*w + 3*b*y - 3*t^2*x*y - 3*t*w*x^2 + 3*t*w + 3*t*x^2*y + 3*t*y - w^2*y + w*x^3 + 3*w*x + 3*x^3*y - 12*x*y) * h2

theorem y_identity (b x y t w : K) (h1 : y^2 = x^3-3*x+b) (h2 : w^2 = t^3-3*t+b) :
    Y b x y t w * (t-x)^3 = Z b x y t w * ((w-y)*(x*(t-x)^2-((w-y)^2-(x+t)*(t-x)^2))-y*(t-x)^3) := by
  dsimp [X, Y, Z]
  linear_combination (-3*b^2 + 6*b*t^3 - 12*b*t^2*x + 6*b*t + 2*b*w^2 + 5*b*w*y + 12*b*x - 3*b*y^2 + 6*t^5*x - 9*t^4*x^2 - 12*t^4 + 2*t^3*w^2 + 2*t^3*w*y + 12*t^3*x - 15*t^2*w^2*x + 6*t^2*w*x*y + 18*t^2*x^2 - 3*t^2*x*y^2 + 15*t*w^2*x^2 + 9*t*w^2 - 3*t*w*x^2*y - 15*t*w*y - 18*t*x + 6*t*y^2 - 2*w^4 - 15*w^2*x + 2*w^2*y^2 - w*y^3 - 9*x^2 + 3*x*y^2) * h1 + (3*b^2 - 15*b*t^2*x + 27*b*t*x^2 + 3*b*t + b*w^2 - 5*b*w*y - 6*b*x^3 - 21*b*x + 3*t^2*w*x*y - 6*t^2*x^4 + 27*t^2*x^2 + 9*t^2 + 3*t*w^2*x^2 - 3*t*w^2 - 6*t*w*x^2*y + 9*t*x^5 - 42*t*x^3 - 27*t*x + w^3*y - 2*w^2*x^3 - 2*w*x^3*y + 15*w*x*y - 3*x^4 + 45*x^2) * h2
theorem x_formula (b x y t w : K) (hd : t-x ≠ 0) (hz : Z b x y t w ≠ 0)
    (h1 : y^2 = x^3-3*x+b) (h2 : w^2 = t^3-3*t+b) :
    X b x y t w / Z b x y t w = ((w-y)/(t-x))^2-x-t := by
  have h := x_identity b x y t w h1 h2
  field_simp
  linear_combination h

theorem y_formula (b x y t w : K) (hd : t-x ≠ 0) (hz : Z b x y t w ≠ 0)
    (h1 : y^2 = x^3-3*x+b) (h2 : w^2 = t^3-3*t+b) :
    Y b x y t w / Z b x y t w = ((w-y)/(t-x))*(x-(((w-y)/(t-x))^2-x-t))-y := by
  have h := y_identity b x y t w h1 h2
  field_simp
  linear_combination h

end Crypto.P256.PointAdd.Distinct

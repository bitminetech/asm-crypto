import Proofs.P256PointDouble.PortMontgomery
import EthLib.Cryptography.Proofs.Secp256r1.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Crypto.P256.PointDouble.Homogeneous

variable {K : Type} [Field K]

def X (b x y z : K) : K :=
  let xx := x*x; let yy := y*y; let zz := z*z
  let xy := x*y; let xz := x*z; let yz := y*z
  let d := b*zz-(xz+xz); let t := d+d+d
  let lo := yy-t; let o := b*(xz+xz)-(zz+(zz+zz))-xx
  lo*(xy+xy)-(yz+yz)*(o+(o+o))

def Y (b x y z : K) : K :=
  let xx := x*x; let yy := y*y; let zz := z*z
  let xz := x*z; let d := b*zz-(xz+xz); let t := d+d+d
  let lo := yy-t; let hi := yy+t
  let o := b*(xz+xz)-(zz+(zz+zz))-xx
  lo*hi+((xx+xx)+xx-(zz+(zz+zz)))*(o+(o+o))

def Z (y z : K) : K := 8*y^3*z

theorem x_formula (b x y z : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : y^2*z = x^3-3*x*z^2+b*z^3) :
    X b x y z / Z y z = ((3*x^2-3*z^2)/(2*y*z))^2 - 2*x/z := by
  have h8 : (8 : K) ≠ 0 := by
    convert pow_ne_zero 3 h2 using 1 <;> norm_num
  unfold X Z
  field_simp
  linear_combination 72*x*hc

theorem y_formula (b x y z : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : y^2*z = x^3-3*x*z^2+b*z^3) :
    Y b x y z / Z y z = ((3*x^2-3*z^2)/(2*y*z)) *
      (x/z - (((3*x^2-3*z^2)/(2*y*z))^2 - 2*x/z)) - y/z := by
  have h8 : (8 : K) ≠ 0 := by
    convert pow_ne_zero 3 h2 using 1 <;> norm_num
  unfold Y Z
  field_simp
  linear_combination -72*(-b*z^3+3*x^3-x*z^2-y^2*z)*hc

theorem slope (x y z : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (3*(x/z)^2-3)/(2*(y/z)) = (3*x^2-3*z^2)/(2*y*z) := by
  field_simp

end Crypto.P256.PointDouble.Homogeneous

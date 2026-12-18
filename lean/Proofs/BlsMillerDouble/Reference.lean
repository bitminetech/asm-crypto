import Reference.BlsMillerDouble
import Proofs.BlsMiller.Line
import Proofs.BlsG2Double.Plan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Crypto.BlsMillerDouble

open BlsMiller (Step apply_product)
open EthLib.Cryptography (BaseField)
open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 millerDouble)
open EthLib.Cryptography.Fp2 (ofFp)

theorem ethlib (t : G2) (xp yp : Fp) (f : Fp12) :
    ((tangent t xp yp).next, f.square * (tangent t xp yp).line) = millerDouble t xp yp f := by
  rw [← apply_product]; rfl

/-- The native call order reuses 2YZ for both the line and the new Z. -/
def plan (t : G2) (xp yp : Fp) : Step :=
  let xx := t.x * t.x
  let zz := t.z * t.z
  let b := t.y * t.y
  let a := xx + xx + xx
  let z := (t.y + t.y) * t.z
  ⟨a * t.x - (b + b), -(a * zz * ofFp xp), z * zz * ofFp yp,
    if EthLib.Cryptography.FieldOps.isZero t.z then t else BlsG2Double.arithmetic t⟩

theorem plan_correct (t : G2) (xp yp : Fp) : plan t xp yp = tangent t xp yp := by
  have two : ofFp (BaseField.ofNat 2 : Fp) = (2 : Fp2) := (Fp2.numeral_eq 2).symm
  have three : ofFp (BaseField.ofNat 3 : Fp) = (3 : Fp2) := (Fp2.numeral_eq 3).symm
  have triple (x : Fp2) : x + x + x = 3 * x := by ring
  have reorder (y z w : Fp2) : (y + y) * z * w = 2 * y * w * z := by ring
  simp only [plan, tangent, two, three, BlsG2Double.formula]
  rw [triple, reorder, ← two_mul]

#print axioms ethlib
#print axioms plan_correct

end Crypto.BlsMillerDouble

import Reference.BlsG1AddAffine
import Proofs.BlsG1Double.Curve

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

namespace Crypto.BlsG1AddAffine

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

def projectedX (p q : G1 Fp) : Fp := q.x * (p.z * p.z)
def projectedY (p q : G1 Fp) : Fp := (q.y * p.z) * (p.z * p.z)

/-- The nonexceptional branch uses the native multiplication and subtraction schedule. -/
def polynomial (p q : G1 Fp) : G1 Fp :=
  let zz := p.z * p.z
  let h := projectedX p q - p.x
  let hh := h * h
  let i := (hh + hh) + (hh + hh)
  let j := h * i
  let dy := projectedY p q - p.y
  let r := dy + dy
  let v := p.x * i
  let x := r * r - j - v - v
  let k := p.y * j
  ⟨x, r * (v - x) - (k + k), (p.z + h) * (p.z + h) - zz - hh⟩

private theorem mixed_formula (p q : G1 Fp) :
    G1.addMixed p q =
      if FieldOps.beq p.x (projectedX p q) then
        if FieldOps.beq p.y (projectedY p q) then p.double else G1.zero
      else polynomial p q := by
  unfold G1.addMixed polynomial projectedX projectedY
  dsimp only
  split
  · rfl
  · rw [G1.mk.injEq]
    constructor
    · ring
    · constructor <;> ring

private theorem one_finite : FieldOps.isZero (FieldOps.one : Fp) = false := by
  decide +kernel

private theorem one_check : FieldOps.beq (FieldOps.one : Fp) FieldOps.one = true := by
  decide +kernel

theorem selected_formula (p q : G1 Fp) (normalized : q.z = FieldOps.one) :
    G1.add p q =
      if FieldOps.isZero p.z then q else
      if FieldOps.beq p.x (projectedX p q) then
        if FieldOps.beq p.y (projectedY p q) then p.double else G1.zero
      else polynomial p q := by
  have finite : FieldOps.isZero q.z = false := by rw [normalized]; exact one_finite
  have one : FieldOps.beq q.z FieldOps.one = true := by rw [normalized]; exact one_check
  unfold G1.add
  simp only [finite, one, Bool.false_eq_true, if_false, if_true, mixed_formula]

theorem decodeAffine_normalized (xy : AffinePoint) :
    (decodeAffine xy).z = FieldOps.one := rfl

end Crypto.BlsG1AddAffine

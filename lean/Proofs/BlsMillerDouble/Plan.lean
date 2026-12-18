import Proofs.BlsMiller.Plan
import Proofs.BlsMillerDouble.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

namespace Crypto.BlsMillerDouble

open BlsMiller
open BlsFp6Mul (fromFp fromFp2)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

def first : List Stage :=
  [ ⟨.square, .x, .x, .w0⟩, ⟨.square, .z, .z, .w1⟩,
    ⟨.square, .y, .y, .w3⟩, ⟨.add, .w0, .w0, .w6⟩,
    ⟨.add, .w6, .w0, .w2⟩, ⟨.mul, .w2, .x, .w6⟩,
    ⟨.add, .w3, .w3, .w5⟩, ⟨.sub, .w6, .w5, .c0⟩,
    ⟨.mul, .w2, .w1, .w5⟩, ⟨.scaleX, .w5, .w5, .w4⟩,
    ⟨.neg, .w4, .w4, .c2⟩, ⟨.add, .y, .y, .w6⟩,
    ⟨.mul, .w6, .z, .w7⟩, ⟨.mul, .w7, .w1, .w5⟩,
    ⟨.scaleY, .w5, .w5, .c3⟩ ]

def remaining : List Stage :=
  [ ⟨.square, .w3, .w3, .w4⟩, ⟨.add, .x, .w3, .w6⟩,
    ⟨.square, .w6, .w6, .w5⟩, ⟨.sub, .w5, .w0, .w1⟩,
    ⟨.sub, .w1, .w4, .w5⟩, ⟨.add, .w5, .w5, .w6⟩,
    ⟨.square, .w2, .w2, .w0⟩, ⟨.add, .w6, .w6, .w5⟩,
    ⟨.sub, .w0, .w5, .x⟩, ⟨.sub, .w6, .x, .w5⟩,
    ⟨.mul, .w2, .w5, .w1⟩, ⟨.add, .w4, .w4, .w5⟩,
    ⟨.add, .w5, .w5, .w6⟩, ⟨.add, .w6, .w6, .w5⟩,
    ⟨.sub, .w1, .w5, .y⟩ ]

def stages (infinity : Bool) : List Stage := if infinity then first else first ++ remaining

theorem disjoint_and_initialized (infinity : Bool) :
    check (stages infinity) (initialized false) (fun _ => true) = true := by
  cases infinity <;> decide +kernel

theorem line_plan (t : G2) (xp yp : Fp) (infinity : Bool) :
    (execute (residue (fromFp xp) (fromFp yp)) (stages infinity) (encode (before t none))).bind readLine =
      some (tangent t xp yp).native.line := by
  rw [map_plan, ← plan_correct]
  cases infinity <;> rfl

theorem first_preserves (t : G2) (xp yp : Fp) :
    (execute (residue (fromFp xp) (fromFp yp)) first (encode (before t none))).bind
      (readState .z) = some (BlsG2Double.coordinates t) := by
  rw [map_plan]
  rfl

/-- The finite path finishes by copying the saved 2YZ into the third coordinate. -/
theorem point_plan (t : G2) (xp yp : Fp) :
    let infinity := EthLib.Cryptography.FieldOps.isZero t.z
    (execute (residue (fromFp xp) (fromFp yp)) (stages infinity) (encode (before t none))).bind
      (readState (if infinity then .z else .w7)) = some (tangent t xp yp).native.point := by
  dsimp only
  rw [map_plan, ← plan_correct]
  unfold plan
  dsimp only
  cases hz : EthLib.Cryptography.FieldOps.isZero t.z <;> rfl

#print axioms disjoint_and_initialized
#print axioms line_plan
#print axioms first_preserves
#print axioms point_plan

end Crypto.BlsMillerDouble

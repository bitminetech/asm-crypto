import Proofs.BlsMillerDouble.Plan
import Proofs.BlsMiller.Native

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

namespace Crypto.BlsMillerDouble
open Crypto.BlsMiller
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.BlsFp6Neg (readFp2)

def infinity (l : Layout) (m : Arm64.Memory) :=
  EthLib.Cryptography.FieldOps.isZero (point l m).z

def result (l : Layout) (m : Arm64.Memory) :=
  reference (readPoint m l.t) (readP m l.p)

variable {l : Layout} {m n : Arm64.Memory}

theorem first_inputs_preserved (steps : PlanExecution l first m n) (v : l.Valid) :
    readPoint n l.t = readPoint m l.t := by
  have x := steps.untouched v (k := .x) (by change 0 + 96 ≤ 288; decide) (by decide +kernel)
  have y := steps.untouched v (k := .y) (by change 96 + 96 ≤ 288; decide) (by decide +kernel)
  have z := steps.untouched v (k := .z) (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  change readFp2 n (l.t + 0#64) = readFp2 m (l.t + 0#64) at x
  rw [BitVec.add_zero] at x
  change readFp2 n (l.t + 96#64) = readFp2 m (l.t + 96#64) at y
  change readFp2 n (l.t + 192#64) = readFp2 m (l.t + 192#64) at z
  unfold readPoint
  rw [x, y, z]

theorem line_computation (dbl : l.addition = false) (flag : Bool) :
    (compute l m (stages flag)).bind readLine = some (result l m).line := by
  unfold compute nativeSlots affine
  rw [if_neg (by simp [dbl])]
  exact line_plan (point l m) (scalars l m).1 (scalars l m).2 flag

theorem point_computation (dbl : l.addition = false) :
    (compute l m (stages (infinity l m))).bind
      (readState (if infinity l m then .z else .w7)) = some (result l m).point := by
  unfold compute nativeSlots affine
  rw [if_neg (by simp [dbl])]
  exact point_plan (point l m) (scalars l m).1 (scalars l m).2

theorem native_result (dbl : l.addition = false) (v : l.Valid) (h : Inputs l m)
    (steps : PlanExecution l (stages (infinity l m)) m n) :
    pointValue n l.line = (result l m).line ∧
    pending l n (if infinity l m then .z else .w7) = (result l m).point :=
  ⟨native_line steps v h (line_computation dbl _), native_point steps v h (point_computation dbl)⟩

#print axioms first_inputs_preserved
#print axioms line_computation
#print axioms point_computation
#print axioms native_result

end Crypto.BlsMillerDouble

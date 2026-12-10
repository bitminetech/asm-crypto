import Proofs.BlsG1Mul.ARMStandardAddInvocation

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_inside)

theorem double_held {base : Word} {s t : State}
    (entry : Prepared .double base s t) (valid : (activeStack s).Valid)
    {p : Word} (hit : (doubleScope base t).exclusive p) : (activeStack s).Contains p := by
  rcases hit with hit | hit
  · change (pointRegion (t.readReg64 .x1)).Contains p at hit
    simp (config := {decide := true}) only [entry.second, if_true] at hit
    change (tempRegion s).Contains p at hit
    rw [temp_slice] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide) p hit
  · change (BlsG1Double.Standard.ARM64.stackRegion t).Contains p at hit
    rw [show BlsG1Double.Standard.ARM64.stackRegion t = BlsG1Double.Standard.ARM64.stackRegion s by
      unfold BlsG1Double.Standard.ARM64.stackRegion; rw [entry.stack],double_stack_slice] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide) p hit

theorem add_held {base : Word} {s t : State}
    (entry : Prepared .add base s t) (valid : (activeStack s).Valid)
    {p : Word} (hit : (addScope base t).exclusive p) : (activeStack s).Contains p := by
  rcases hit with hit | hit
  · change (pointRegion (t.readReg64 .x2)).Contains p at hit
    simp only [entry.result (by decide), if_neg (by decide : Child.add ≠ Child.finish)] at hit
    rw [show pointRegion s.sp = accRegion s from rfl,acc_slice] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide) p hit
  · change (BlsG1Add.Standard.ARM64.stackRegion t).Contains p at hit
    rw [show BlsG1Add.Standard.ARM64.stackRegion t = BlsG1Add.Standard.ARM64.stackRegion s by
      unfold BlsG1Add.Standard.ARM64.stackRegion; rw [entry.stack],add_stack_slice] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 1856; decide) (by decide) p hit


#print axioms double_held
#print axioms add_held
end Crypto.BlsG1Mul.ARM64.Standard

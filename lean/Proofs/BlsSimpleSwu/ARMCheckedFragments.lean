import Proofs.BlsSimpleSwu.ARMArguments
import Proofs.BlsSimpleSwu.ARMCapture
import Proofs.BlsSimpleSwu.ARMReturn

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage decodeAt)
open Crypto.ARM64.Linked (Operation PureOperation)

abbrev Checked (offset : Nat) (ops : List Instr) : Prop :=
  checkStraightLine (routineImage arm64Instructions) offset ops = true


def zeroBlock := slice 100 188
def jump := Arm64.Instr.b 96
def firstRootTest := Arm64.Instr.cbz .W64 false .x0 48
def secondRootTest := Arm64.Instr.cbz .W64 true .x0 196

theorem entry_checked : Checked 0 capture := by decide +kernel

theorem zero_checked : Checked 100 zeroBlock := by decide +kernel

theorem jump_checked : decodeAt (routineImage arm64Instructions) 232 = some jump := by decide +kernel

theorem x_copy_checked : Checked 328 (slice 328 384) := by decide +kernel

theorem first_test_checked : Checked 408 [firstRootTest] := by decide +kernel

theorem second_test_checked : Checked 452 [secondRootTest] := by decide +kernel

theorem point_copy_checked : Checked 480 (slice 480 584) := by decide +kernel

theorem sign_checked : Checked 584 (slice 584 600) := by decide +kernel

theorem success_checked : Checked 612 returnSuccess := by decide +kernel

theorem failure_checked : Checked 648 returnFailure := by decide +kernel

#print axioms entry_checked
#print axioms zero_checked
#print axioms jump_checked
#print axioms x_copy_checked
#print axioms first_test_checked
#print axioms second_test_checked
#print axioms point_copy_checked
#print axioms sign_checked
#print axioms success_checked
#print axioms failure_checked

end Crypto.BlsSimpleSwu.ARM64

import Proofs.BlsG1Mul.ARMStandardCalls

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsG1MulStandardImage

theorem Child.saved (c : Child) (s : State) :
    (c.entered s).readReg64 .x19 = s.readReg64 .x19 ∧
    (c.entered s).readReg64 .x20 = s.readReg64 .x20 ∧
    (c.entered s).readReg64 .x21 = s.readReg64 .x21 ∧
    (c.entered s).readReg64 .x22 = s.readReg64 .x22 := by
  cases c <;> simp (config := {decide := true}) [Child.entered, Child.args, Child.jump, Child.target,
    Child.callOffset, arm64DoubleDelta, arm64AddDelta, runDecoded, execInstWithSvc, execAddSubImm,
    evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setPC, RegFile.read, RegFile.write, addWithCarry64_add]

#print axioms Child.saved
end Crypto.BlsG1Mul.ARM64.Standard

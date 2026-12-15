import Proofs.Secp256k1LiftX.Plan
import Proofs.Secp256k1LiftX.ARMPaths

namespace Crypto.Secp256k1.LiftX.ARM64

set_option maxRecDepth 19000
set_option maxHeartbeats 10500000

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def slotAddress (s : State) (slot : Slot) : BitVec 64 :=
  (match slot.owner with
   | .stack => s.sp
   | .output => s.readReg64 .x19) + BitVec.ofNat 64 slot.offset

def argumentValue (s : State) : Operand → BitVec 64
  | .slot slot => slotAddress s slot
  | .encoding => s.readReg64 .x28 + 72#64
  | .seven => s.pc + 4000#64
  | .exponent => s.pc + 4044#64

structure PreparedCall (i : CallIndex) (s t : State) : Prop where
  left : t.readReg64 .x0 = slotAddress s (plan i).left
  right : t.readReg64 .x1 = argumentValue s (plan i).right
  constants : t.readReg64 .x2 = s.readReg64 .x28
  result : t.readReg64 .x3 = slotAddress s (plan i).result
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

theorem prepare_arguments (i : CallIndex) (s : State) : PreparedCall i s (runDecoded (callArguments i) s) := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> simp (config := {decide := true}) [callArguments, moveArgument, addressArgument, plan, slotAddress, Slot.owner, Slot.offset, argumentValue, runDecoded,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x28, Arm64.Reg.xzr,
      addWithCarry64_add, BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.ARM64

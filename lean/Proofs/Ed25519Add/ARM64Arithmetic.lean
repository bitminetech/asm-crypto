import Proofs.Ed25519Add.ARM64Code

namespace Crypto.Ed25519.Add.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words addLimbs addCarry38 mask38)
open Crypto.X25519.Add.ARM64 (leftWords)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

@[simp] private theorem write_reg_flags (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pstate = s.pstate := by cases r <;> rfl

private theorem scale_mask (c : Bool) :
    (if c = true then 38#64 else 0#64) = mask38 c := by cases c <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem fold_effect (s : Arm64.State) :
    let out := runDecoded fold s
    (leftWords out, out.pstate.c) = addCarry38 (leftWords s, s.pstate.c) ∧
      out.readReg64 .x12 = 38#64 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [fold, runDecoded, Arm64.execInstWithSvc,
    Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.execMoveWide,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x11, Arm64.Reg.x12, leftWords, addCarry38, addLimbs, result, carry,
    Arm64.shiftVal, Arm64.shift64, scale_mask]

end Crypto.Ed25519.Add.ARM64

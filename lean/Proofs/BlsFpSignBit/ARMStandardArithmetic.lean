import Proofs.BlsFpSignBit.ARMStandardCode
import Proofs.BlsFpSignBit.Arithmetic
import Proofs.BlsFpNeg.ARM64Arithmetic

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsFpNeg (subLimbs)
open Crypto.BlsFpNeg.ARM64 (inputWords outputWords armSubWord difference)
open Crypto.X25519.Add (Word)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem compare_borrow (s : State) :
    (!(runDecoded compare s).pstate.c) = (subLimbs (outputWords s) (inputWords s)).2 := by
  have nonBorrow (a b : Word) (carry : Bool) := (armSubWord a b carry).2
  simp (config := {decide := true}) [compare, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.xzr, inputWords, outputWords, subLimbs,
    nonBorrow, Arm64.shiftVal, Arm64.shift64]

theorem carry_value (s : State) :
    (runDecoded [readBorrow] s).readReg64 .x9 = BitVec.ofNat 64 (!s.pstate.c).toNat := by
  cases carry : s.pstate.c <;>
    simp [readBorrow, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.ConditionHolds,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, carry]

set_option maxRecDepth 10000 in
theorem difference_input (s : State) : inputWords (runDecoded difference s) = inputWords s := by
  simp (config := {decide := true}) [difference, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, inputWords]

theorem sign_arithmetic (s : State) (constant : outputWords s = Crypto.BlsFpNeg.modulusWords) :
    (runDecoded [readBorrow] (runDecoded compare (runDecoded difference s))).readReg64 .x9 =
      signWord (inputWords s) := by
  rw [carry_value, compare_borrow, (Crypto.BlsFpNeg.ARM64.difference_effect s).1,
    difference_input, constant, signWord]

end Crypto.BlsFpSignBit.ARM64.StandardCall

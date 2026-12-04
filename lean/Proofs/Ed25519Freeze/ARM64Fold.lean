import Proofs.Ed25519Freeze.ARM64Arithmetic

namespace Crypto.Ed25519.Freeze.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word addLimbs)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem fold_effect (s : Arm64.State) (scale : s.readReg64 .x14 = 19) :
    let out := runDecoded fold s
    outputWords out = foldWords (outputWords s) ∧ out.readReg64 .x14 = 19 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [fold, runDecoded, Arm64.execInstWithSvc,
    Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, outputWords, foldWords, clearHigh,
    clearTop, topBit, addSmall, addLimbs, result, carry, Arm64.shiftVal, Arm64.shift64,
    BitVec.mul_comm, scale]

end Crypto.Ed25519.Freeze.ARM64

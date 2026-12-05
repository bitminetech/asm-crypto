import Proofs.BlsFp12CyclotomicPow.ARMControl
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def quiet (s : Arm64.State) : InstructionObservation :=
  ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩

theorem positive_trace (s : Arm64.State) :
    instructionObservation positive s =
      ⟨s.pc, s.pc + (if s.readReg64 .x21 = 0#64 then 4#64 else 204#64), s.sp, s.sp, []⟩ := by
  have eq := positive_effect s
  unfold instructionObservation
  change (⟨s.pc, (runDecoded [positive] s).pc, s.sp, (runDecoded [positive] s).sp, []⟩ :
      InstructionObservation) = _
  rw [eq]
  split <;> rfl

theorem test_trace (s : Arm64.State) (bounded : (s.readReg64 .x22).toNat < 64) :
    decodedEvents [testBit, skipMultiply] s =
      [quiet s, ⟨s.pc + 4#64,
        s.pc + (if (s.readReg64 .x21).getLsbD (s.readReg64 .x22).toNat then 8#64 else 24#64),
        s.sp, s.sp, []⟩] := by
  let shift := runDecoded [testBit] s
  have shiftPC : shift.pc = s.pc + 4#64 := by
    change (runDecoded [testBit] s).pc = _
    rw [shift_effect]; rfl
  have shiftSP : shift.sp = s.sp := by
    change (runDecoded [testBit] s).sp = _
    rw [shift_effect]; rfl
  have testSP : (runDecoded [testBit, skipMultiply] s).sp = s.sp := by
    change (runDecoded [skipMultiply] shift).sp = _
    change (if (shift.readReg64 .x9).getLsbD 0 == false then shift.setPC (shift.pc + 20#64)
      else shift.advancePC).sp = _
    split <;> exact shiftSP
  change ([⟨s.pc, shift.pc, s.sp, shift.sp, []⟩,
    ⟨shift.pc, (runDecoded [testBit, skipMultiply] s).pc, shift.sp,
      (runDecoded [testBit, skipMultiply] s).sp, []⟩] : List InstructionObservation) = _
  rw [shiftPC, shiftSP, testSP, multiply_guard s bounded]
  rfl

theorem latch_trace (s : Arm64.State) (bounded : (s.readReg64 .x22).toNat < 64) :
    decodedEvents latch s =
      [quiet s, ⟨s.pc + 4#64, s.pc + (if s.readReg64 .x22 = 0#64 then 8#64 else -36#64),
        s.sp, s.sp, []⟩] := by
  let mid := runDecoded [decrement] s
  have outSP : (runDecoded latch s).sp = s.sp := by
    change (if Arm64.ConditionHolds .GE mid.pstate then mid.setPC (mid.pc + (-40#64))
      else mid.advancePC).sp = _
    split <;> rfl
  change ([⟨s.pc, mid.pc, s.sp, mid.sp, []⟩, ⟨mid.pc, (runDecoded latch s).pc, mid.sp,
    (runDecoded latch s).sp, []⟩] : List InstructionObservation) = _
  rw [outSP, (latch_control s bounded).2]
  rfl

end Crypto.BlsFp12CyclotomicPow.ARM64

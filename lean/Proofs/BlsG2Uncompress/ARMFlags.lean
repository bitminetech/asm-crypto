import Proofs.BlsG2Uncompress.ARMCode
import Proofs.ChaCha20.ARM64Round
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private def infinityCmp : Instr := .addSubImm .W32 .SUBS .xzr .x21 0xc0 false
private def infinityReject : Instr := .bCond .NE 0x2b8

theorem compare_infinity_shape : compareInfinityHeader = [infinityCmp, infinityReject] := by decide +kernel

private theorem infinity_flag (word : BitVec 32) :
    (AddWithCarry32 word 4294967103#32 true).2.z = (word == 192#32) := by
  have value : (AddWithCarry32 word 4294967103#32 true).1 = word - 192#32 := by
    simp [AddWithCarry32, BitVec.truncate_eq_setWidth, BitVec.setWidth_add,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.sub_eq_add_neg, BitVec.add_comm]
    rw [BitVec.add_comm word 4294967103#32, ← BitVec.add_assoc,
      show 1#32 + 4294967103#32 = 4294967104#32 from rfl, BitVec.add_comm]
  change ((AddWithCarry32 word 4294967103#32 true).1 == 0#32) = _
  rw [value]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

structure BranchResult (s out : State) (offset : BitVec 64) : Prop where
  pc : out.pc = s.pc + offset
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  live : out.status = s.status
  regs : out.regs = s.regs

theorem compare_infinity_effect (s : State) :
    BranchResult s (runDecoded compareInfinityHeader s)
      (if s.readReg32 .x21 = 192#32 then 8#64 else 0x2bc) := by
  rw [compare_infinity_shape]
  constructor <;>
    simp (config := {decide := true}) [infinityCmp, infinityReject, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, ConditionHolds, State.readReg, State.writeReg, State.writeReg64,
      State.readReg64, State.readReg32, State.setPState, State.advancePC, State.setPC,
      RegFile.read, infinity_flag, BitVec.add_assoc]
  all_goals split <;> simp_all

def infinityHeaderEvents (pc sp : BitVec 64) (valid : Bool) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + (if valid then 8#64 else 0x2bc), sp, sp, []⟩]

theorem compare_infinity_events (s : State) :
    decodedEvents compareInfinityHeader s =
      infinityHeaderEvents s.pc s.sp (s.readReg32 .x21 == 192#32) := by
  let mid := execute infinityCmp s
  have midPC : mid.pc = s.pc + 4#64 := by
    simp [mid, infinityCmp, execute, execInstWithSvc, execAddSubImm, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC]
    split <;> rfl
  have midSP : mid.sp = s.sp := by
    simp [mid, infinityCmp, execute, execInstWithSvc, execAddSubImm, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC]
    split <;> rfl
  have run : execute infinityReject mid = runDecoded compareInfinityHeader s := by
    rw [compare_infinity_shape]
    rfl
  have facts := compare_infinity_effect s
  rw [compare_infinity_shape]
  change ([⟨s.pc, mid.pc, s.sp, mid.sp, []⟩,
    ⟨mid.pc, (execute infinityReject mid).pc, mid.sp, (execute infinityReject mid).sp, []⟩] :
      List InstructionObservation) = _
  rw [midPC, midSP, run, facts.pc, facts.stack]
  simp only [infinityHeaderEvents, beq_iff_eq]

theorem nonzero_test (s : State) (reg : Reg) (offset : BitVec 64) :
    execute (.cbz .W64 true reg offset) s =
      if s.readReg64 reg = 0 then s.advancePC else s.setPC (s.pc + offset) := by
  by_cases zero : s.readReg64 reg = 0
  · simp [execute, execInstWithSvc, State.readReg, zero]
  · simp [execute, execInstWithSvc, State.readReg]

theorem test_high_shape : testHigh = [.cbz .W64 true .x0 0x16c] := by decide +kernel

theorem test_low_shape : testLow = [.cbz .W64 true .x0 0x15c] := by decide +kernel

theorem test_sqrt_shape : testSqrt = [.cbz .W64 true .x0 0x11c] := by decide +kernel

#print axioms compare_infinity_shape
#print axioms compare_infinity_effect
#print axioms compare_infinity_events
#print axioms nonzero_test
#print axioms test_high_shape
#print axioms test_low_shape
#print axioms test_sqrt_shape

end Crypto.BlsG2Uncompress.ARM64

import Proofs.BlsSimpleSwu.ARMCode
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

private def statusCode (status : BitVec 16) : Instr := .moveWide .W64 .MOVZ .x0 status 0
private def statusWritten (status : BitVec 16) (s : State) := runDecoded [statusCode status] s
private def released (status : BitVec 16) (s : State) := releaseLocals (statusWritten status s) 880

def finish (status : BitVec 16) := [statusCode status] ++ callerLeave 880

def returned (status : BitVec 16) (s : State) := runDecoded (finish status) s

def returnSuccess := slice 612 648
def returnFailure := slice 648 684

theorem return_shapes : returnSuccess = finish 0 ∧ returnFailure = finish 10 := by decide +kernel

private theorem status_written (status : BitVec 16) (s : State) :
    statusWritten status s = (s.writeReg64 .x0 (status.zeroExtend 64)).advancePC := by
  simp [statusWritten, statusCode, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.write]

private theorem release_run (status : BitVec 16) (s : State) :
    runDecoded [addImm .sp .sp 880] (statusWritten status s) = released status s := release_locals _ _

def returnEvents (pc sp lr : Word) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩ ::
  ⟨pc + 4#64, pc + 8#64, sp, sp + 880#64, []⟩ ::
  frameReturnEvents (pc + 8#64) (sp + 880#64) 96#64 lr

structure Returned (status : BitVec 16) (origin s : State) : Prop where
  memory : (returned status s).mem = s.mem
  stack : (returned status s).sp = origin.sp
  pc : (returned status s).pc = origin.readReg64 .lr
  live : (returned status s).status = .Running
  value : (returned status s).readReg64 .x0 = status.zeroExtend 64
  saved : ∀ i : Fin 12,
    (returned status s).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  events : decodedEvents (finish status) s = returnEvents s.pc s.sp (origin.readReg64 .lr)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4500000 in
theorem finish_effect (status : BitVec 16) (origin s : State)
    (stack : s.sp = origin.sp - 976#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val)) : Returned status origin s := by
  have releaseSP : (released status s).sp = s.sp + 880#64 := by
    rw [released, status_written]
    rfl
  have releasePC : (released status s).pc = s.pc + 8#64 := by
    rw [released, status_written]
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have frame : (released status s).sp = origin.sp - 96#64 := by
    rw [releaseSP, stack]
    bv_omega
  have mem : (released status s).mem = s.mem := by rw [released, status_written]; rfl
  have releaseAligned : (released status s).spAligned = true := by
    rw [State.spAligned, frame,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)]
    decide
  have readable (i : Fin 12) : (released status s).mem.canRead ((released status s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, frame]
    exact read i
  have original (i : Fin 12) : (released status s).mem.read64 ((released status s).sp + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val) := by
    rw [mem, frame]
    exact saved i
  have execution : returned status s = restoreState (released status s) 96#64 := by
    unfold returned finish
    rw [run_append]
    exact leave_caller (statusWritten status s) 880 releaseAligned readable
  have statusEvent : instructionObservation (statusCode status) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
    unfold instructionObservation
    change (⟨s.pc, (statusWritten status s).pc, s.sp, (statusWritten status s).sp, _⟩ : InstructionObservation) = _
    rw [status_written]
    rfl
  have releaseEvent : instructionObservation (addImm .sp .sp 880) (statusWritten status s) =
      ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 880#64, []⟩ := by
    unfold instructionObservation
    rw [show Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 880) (statusWritten status s) = released status s from
      release_locals _ _]
    dsimp only
    rw [releasePC, releaseSP, status_written]
    rfl
  have events : decodedEvents (finish status) s = returnEvents s.pc s.sp (origin.readReg64 .lr) := by
    change decodedEvents ([statusCode status] ++ [addImm .sp .sp 880] ++ restoreCode 96#64) s = _
    rw [show [statusCode status] ++ [addImm .sp .sp 880] ++ restoreCode 96#64 =
      [statusCode status] ++ ([addImm .sp .sp 880] ++ restoreCode 96#64) from rfl]
    rw [decodedEvents_append, decodedEvents_append]
    change [instructionObservation (statusCode status) s] ++
      ([instructionObservation (addImm .sp .sp 880) (statusWritten status s)] ++
        decodedEvents (restoreCode 96#64) (runDecoded [addImm .sp .sp 880] (statusWritten status s))) = _
    rw [statusEvent, releaseEvent, release_run, restore_code_events _ _ releaseAligned readable,
      show (released status s).mem.read64 ((released status s).sp + 8#64) = origin.readReg64 .lr from original ⟨1, by decide⟩,
      releasePC, releaseSP]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [execution]; exact mem
  · rw [execution]
    change (released status s).sp + 96#64 = _
    rw [frame, BitVec.sub_add_cancel]
  · rw [execution]; exact original ⟨1, by decide⟩
  · rw [execution, released, status_written]; exact live
  · rw [execution, released, status_written]; rfl
  · intro i
    rw [execution]
    exact (restored_register _ _ i).trans (original i)

#print axioms return_shapes
#print axioms finish_effect

end Crypto.BlsSimpleSwu.ARM64

import Proofs.BlsG2Compress.ARMEmit
import Proofs.BlsG2Compress.ARMLinked
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

private def statusCode : Instr := .moveWide .W64 .MOVZ .x0 0 0
private def statusWritten (s : State) := runDecoded [statusCode] s
private def released (s : State) := releaseLocals (statusWritten s) 208

def returned (s : State) := runDecoded finish s

private theorem status_written (s : State) :
    statusWritten s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [statusWritten, statusCode, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.write]

private theorem release_run (s : State) :
    runDecoded [addImm .sp .sp 208] (statusWritten s) = released s := release_locals _ _

def returnEvents (pc sp lr : Word) : List InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, []⟩ ::
  ⟨pc + 4#64, pc + 8#64, sp, sp + 208#64, []⟩ ::
  frameReturnEvents (pc + 8#64) (sp + 208#64) 96#64 lr

structure Returned (origin s : State) : Prop where
  memory : (returned s).mem = s.mem
  stack : (returned s).sp = origin.sp
  pc : (returned s).pc = origin.readReg64 .lr
  live : (returned s).status = .Running
  status : (returned s).readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12,
    (returned s).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  events : decodedEvents finish s = returnEvents s.pc s.sp (origin.readReg64 .lr)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4500000 in
theorem finish_effect (origin s : State)
    (stack : s.sp = origin.sp - 304#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
      origin.readReg64 (savedRegister i.val)) : Returned origin s := by
  have releaseSP : (released s).sp = s.sp + 208#64 := by
    rw [released, status_written]
    rfl
  have releasePC : (released s).pc = s.pc + 8#64 := by
    rw [released, status_written]
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have frame : (released s).sp = origin.sp - 96#64 := by
    rw [releaseSP, stack]
    bv_omega
  have mem : (released s).mem = s.mem := by rw [released, status_written]; rfl
  have releaseAligned : (released s).spAligned = true := by
    rw [State.spAligned, frame,
      Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub _ _ (eq_of_beq align) (by decide)]
    decide
  have readable (i : Fin 12) : (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [mem, frame]
    exact read i
  have original (i : Fin 12) : (released s).mem.read64 ((released s).sp + BitVec.ofNat 64 (8 * Fin.val i)) =
      origin.readReg64 (savedRegister i.val) := by
    rw [mem, frame]
    exact saved i
  have execution : returned s = restoreState (released s) 96#64 := by
    unfold returned
    change runDecoded ([statusCode] ++ callerLeave 208) s = _
    rw [run_append]
    exact leave_caller (statusWritten s) 208 releaseAligned readable
  have statusEvent : instructionObservation statusCode s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
    unfold instructionObservation
    change (⟨s.pc, (statusWritten s).pc, s.sp, (statusWritten s).sp, _⟩ : InstructionObservation) = _
    rw [status_written]
    rfl
  have releaseEvent : instructionObservation (addImm .sp .sp 208) (statusWritten s) =
      ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 208#64, []⟩ := by
    unfold instructionObservation
    rw [show Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 208) (statusWritten s) = released s from
      release_locals _ _]
    dsimp only
    rw [releasePC, releaseSP, status_written]
    rfl
  have events : decodedEvents finish s = returnEvents s.pc s.sp (origin.readReg64 .lr) := by
    change decodedEvents ([statusCode] ++ [addImm .sp .sp 208] ++ restoreCode 96#64) s = _
    rw [show [statusCode] ++ [addImm .sp .sp 208] ++ restoreCode 96#64 =
      [statusCode] ++ ([addImm .sp .sp 208] ++ restoreCode 96#64) from rfl]
    rw [decodedEvents_append, decodedEvents_append]
    change [instructionObservation statusCode s] ++
      ([instructionObservation (addImm .sp .sp 208) (statusWritten s)] ++
        decodedEvents (restoreCode 96#64) (runDecoded [addImm .sp .sp 208] (statusWritten s))) = _
    rw [statusEvent, releaseEvent, release_run, restore_code_events _ _ releaseAligned readable,
      show (released s).mem.read64 ((released s).sp + 8#64) = origin.readReg64 .lr from original ⟨1, by decide⟩,
      releasePC, releaseSP]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [execution]; exact mem
  · rw [execution]
    change (released s).sp + 96#64 = _
    rw [frame, BitVec.sub_add_cancel]
  · rw [execution]; exact original ⟨1, by decide⟩
  · rw [execution, released, status_written]; exact live
  · rw [execution, released, status_written]; rfl
  · intro i
    rw [execution]
    exact (restored_register _ _ i).trans (original i)

end Crypto.BlsG2Compress.ARM64

import Proofs.BlsKeyCacheFill.ARMFrame
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

def success := span 82 1
def leaveFrame := span 83 8

theorem restore_split : restore = success ++ leaveFrame := by decide +kernel

theorem restore_bytes : leaveFrame = callerLeave 144 := by decide +kernel

def released (s : State) := releaseLocals s 144
def returned (s : State) := runDecoded leaveFrame s

def returnEvents (pc sp lr : Word) : List InstructionObservation :=
  ⟨pc,pc+4#64,sp,sp+144#64,[]⟩ :: frameReturnEvents (pc+4#64) (sp+144#64) 96#64 lr

structure Returned (origin s : State) : Prop where
  memory : (returned s).mem = s.mem
  stack : (returned s).sp = origin.sp
  pc : (returned s).pc = origin.readReg64 .lr
  live : (returned s).status = .Running
  value : (returned s).readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12,
    (returned s).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  events : decodedEvents leaveFrame s = returnEvents s.pc s.sp (origin.readReg64 .lr)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4500000 in
theorem finish_effect (origin s : State)
    (stack : s.sp = origin.sp - 240#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val : Nat)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val : Nat)) =
      origin.readReg64 (savedRegister i.val)) : Returned origin s := by
  have releaseSP : (released s).sp = s.sp + 144#64 := rfl
  have releasePC : (released s).pc = s.pc + 4#64 := rfl
  have frame : (released s).sp = origin.sp - 96#64 := by
    rw [releaseSP, stack]
    bv_omega
  have mem : (released s).mem = s.mem := by rw [released]; rfl
  have releaseAligned : (released s).spAligned = true := by
    rw [State.spAligned, frame,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)]
    decide
  have readable (i : Fin 12) : (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * i.val : Nat)) 8 = true := by
    rw [mem, frame]
    exact read i
  have original (i : Fin 12) : (released s).mem.read64 ((released s).sp + BitVec.ofNat 64 (8 * i.val : Nat)) =
      origin.readReg64 (savedRegister i.val) := by
    rw [mem, frame]
    exact saved i
  have execution : returned s = restoreState (released s) 96#64 := by
    rw [returned,restore_bytes]
    exact leave_caller s 144 releaseAligned readable
  have releaseEvent : instructionObservation (addImm .sp .sp 144) s =
      ⟨s.pc,s.pc+4#64,s.sp,s.sp+144#64,[]⟩ := by
    unfold instructionObservation
    rw [show Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 144) s = released s from release_locals _ _]
    rfl
  have events : decodedEvents leaveFrame s = returnEvents s.pc s.sp (origin.readReg64 .lr) := by
    rw [restore_bytes]
    change decodedEvents ([addImm .sp .sp 144] ++ restoreCode 96#64) s = _
    rw [decodedEvents_append]
    have step : runDecoded [addImm .sp .sp 144] s = released s := release_locals _ _
    rw [step,restore_code_events _ _ releaseAligned readable,
      show (released s).mem.read64 ((released s).sp + 8#64) = origin.readReg64 .lr from original ⟨1,by decide⟩,
      releasePC,releaseSP]
    change instructionObservation (addImm .sp .sp 144) s :: _ = _
    rw [releaseEvent]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [execution]; exact mem
  · rw [execution]
    change (released s).sp + 96#64 = _
    rw [frame, BitVec.sub_add_cancel]
  · rw [execution]; exact original ⟨1, by decide⟩
  · rw [execution, released]; exact live
  · rw [execution, released]; rfl
  · intro i
    rw [execution]
    exact (restored_register _ _ i).trans (original i)

end Crypto.BlsKeyCacheFill.ARM64

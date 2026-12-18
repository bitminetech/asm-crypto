import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsHashToG2Point.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

def statusCode : Instr := .moveWide .W64 .MOVZ .x0 0 0

def finish := restoreCode 96#64

def returned (s : State) := runDecoded finish s

theorem return_shapes : slice 216 248 = statusCode :: finish ∧ slice 220 248 = finish := by
  decide +kernel

theorem status_written (s : State) :
    runDecoded [statusCode] s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [statusCode, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.write]

theorem status_event (s : State) :
    instructionObservation statusCode s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  change (⟨s.pc, (runDecoded [statusCode] s).pc, s.sp, (runDecoded [statusCode] s).sp, _⟩ : InstructionObservation) = _
  rw [status_written]
  rfl

structure Returned (origin s : State) : Prop where
  memory : (returned s).mem = s.mem
  stack : (returned s).sp = origin.sp
  pc : (returned s).pc = origin.readReg64 .lr
  live : (returned s).status = .Running
  value : (returned s).readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12,
    (returned s).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  events : decodedEvents (finish) s = frameReturnEvents s.pc s.sp 96#64 (origin.readReg64 .lr)

set_option maxRecDepth 12500 in
set_option maxHeartbeats 4500000 in
theorem finish_effect (origin s : State)
    (stack : s.sp = origin.sp - 96#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val)) : Returned origin s := by
  have frame := stack
  have releaseAligned : s.spAligned = true := by
    rw [State.spAligned, frame,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)]
    decide
  have readable (i : Fin 12) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame]
    exact read i
  have original (i : Fin 12) : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val) := by
    rw [frame]
    exact saved i
  have execution : returned s = restoreState s 96#64 :=
    Crypto.HMACSHA256.ARM64.return_code _ _ releaseAligned readable
  have events : decodedEvents finish s = frameReturnEvents s.pc s.sp 96#64 (origin.readReg64 .lr) := by
    rw [finish, restore_code_events _ _ releaseAligned readable,
      show s.mem.read64 (s.sp + 8#64) = origin.readReg64 .lr from original ⟨1, by decide⟩]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [execution]; rfl
  · rw [execution]
    change s.sp + 96#64 = _
    rw [frame, BitVec.sub_add_cancel]
  · rw [execution]; exact original ⟨1, by decide⟩
  · rw [execution]; exact live
  · rw [execution]; rfl
  · intro i
    rw [execution]
    exact (restored_register _ _ i).trans (original i)

#print axioms return_shapes
#print axioms status_written
#print axioms status_event
#print axioms finish_effect

end Crypto.BlsHashToG2Point.ARM64

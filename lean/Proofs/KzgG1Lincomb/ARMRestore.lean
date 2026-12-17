import Proofs.KzgG1Lincomb.ARMOperations
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Kzg.G1Lincomb.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

abbrev leaveFrame := leave

theorem restore_bytes : leaveFrame = restoreCode 96#64 := by decide +kernel

def returned (s : State) := runDecoded leaveFrame s

def returnEvents (pc sp lr : Word) : List InstructionObservation :=
  frameReturnEvents pc sp 96#64 lr

structure RestoredFrame (origin s : State) : Prop where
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
    (stack : s.sp = origin.sp - 96#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val : Nat)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val : Nat)) =
      origin.readReg64 (savedRegister i.val)) : RestoredFrame origin s := by
  have releaseAligned : s.spAligned = true := by
    rw [State.spAligned, stack,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq align) (by decide)]
    decide
  have readable (i : Fin 12) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val : Nat)) 8 = true := by
    rw [stack]
    exact read i
  have original (i : Fin 12) : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val : Nat)) =
      origin.readReg64 (savedRegister i.val) := by
    rw [stack]
    exact saved i
  have execution : returned s = restoreState s 96#64 := by
    rw [returned,restore_bytes]
    exact Crypto.HMACSHA256.ARM64.return_code _ _ releaseAligned readable
  have events : decodedEvents leaveFrame s = returnEvents s.pc s.sp (origin.readReg64 .lr) := by
    rw [restore_bytes,restore_code_events _ _ releaseAligned readable,
      show s.mem.read64 (s.sp + 8#64) = origin.readReg64 .lr from original ⟨1,by decide⟩]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [execution]; rfl
  · rw [execution]
    change s.sp + 96#64 = _
    rw [stack, BitVec.sub_add_cancel]
  · rw [execution]; exact original ⟨1, by decide⟩
  · rw [execution]; exact live
  · rw [execution]; rfl
  · intro i
    rw [execution]
    exact (restored_register _ _ i).trans (original i)

end Crypto.Kzg.G1Lincomb.ARM64

import Proofs.BlsHashToG2.Report
import Proofs.BlsHashToG2.ARMCode
import Proofs.BlsHashToG2Point.ARMReturn
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsHashToG2.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

def statusCode (r : Report) : Instr :=
  .moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 r.value) 0

def finish := callerLeave 192
def returned (s : State) := runDecoded finish s

set_option maxRecDepth 30000 in
theorem return_shapes (r : Report) :
    slice (252 + 36*r.index) (288 + 36*r.index) = statusCode r :: finish := by
  cases r <;> decide +kernel

theorem status_written (r : Report) (s : State) :
    runDecoded [statusCode r] s = (s.writeReg64 .x0 (BitVec.ofNat 64 r.value)).advancePC := by
  cases r <;> simp (config := {decide := true}) [statusCode,Report.value,runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg, State.writeReg64,
    State.advancePC, Arm64.RegFile.write]

theorem status_event (r : Report) (s : State) :
    instructionObservation (statusCode r) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  change (⟨s.pc, (runDecoded [statusCode r] s).pc, s.sp, (runDecoded [statusCode r] s).sp, _⟩ : InstructionObservation) = _
  rw [status_written]
  rfl

theorem release (s : State) : returned s =
    Crypto.BlsHashToG2Point.ARM64.returned (releaseLocals s 192) := by
  change runDecoded (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 192) s) = _
  rw [release_locals]
  rfl

theorem finish_effect (origin s : State)
    (stack : s.sp = origin.sp - 288#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val)) :
    Crypto.BlsHashToG2Point.ARM64.Returned origin (releaseLocals s 192) := by
  refine Crypto.BlsHashToG2Point.ARM64.finish_effect _ _ ?_ align live read saved
  change s.sp + 192#64 = _
  rw [stack]
  bv_omega

#print axioms return_shapes
#print axioms status_written
#print axioms status_event
#print axioms release
#print axioms finish_effect

end Crypto.BlsHashToG2.ARM64

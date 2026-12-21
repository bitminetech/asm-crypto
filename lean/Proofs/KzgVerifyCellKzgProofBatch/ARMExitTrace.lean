import Proofs.KzgVerifyCellKzgProofBatch.ARMDispatch
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 14400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.ExitTrace

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave frameBase)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents)

def Readable (s : State) :=
  ((frameBase .cell s &&& 15#64) == 0#64) = true ∧
  ∀ i : Fin 12, s.mem.canRead (frameBase .cell s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem return_events (s : State) (read : Readable s) :
    decodedEvents (leave .cell) s =
      ⟨s.pc,s.pc+4#64,s.sp,frameBase .cell s,[]⟩ ::
      frameReturnEvents (s.pc+4#64) (frameBase .cell s) 96#64
        (s.mem.read64 (frameBase .cell s + 8#64)) := by
  change decodedEvents (callerLeave 144) s = _
  let next := releaseLocals s 144
  have restore := restore_code_events next 96#64 read.1 read.2
  change instructionObservation (addImm .sp .sp 144) s ::
    decodedEvents _ (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 144) s) = _
  rw [release_locals,restore]
  have ev : instructionObservation (addImm .sp .sp 144) s =
      ⟨s.pc,s.pc+4#64,s.sp,frameBase .cell s,[]⟩ := by
    unfold instructionObservation
    rw [show execInstWithSvc noSyscalls (addImm .sp .sp 144) s = next from release_locals s 144]
    rfl
  rw [ev]
  rfl

#print axioms return_events
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.ExitTrace

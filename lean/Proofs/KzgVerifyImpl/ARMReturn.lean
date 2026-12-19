import Proofs.KzgVerifyImpl.ARMCode
import Proofs.BlsHashToG2Point.ARMReturn
import Proofs.BlsFpToBytes.ARMCall
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem frameReturnEvents
  restoreCode restoreState restore_code_events restored_register savedRegister)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerLeave leave_caller releaseLocals release_locals run_append)

def finish := restoreCode 96#64
def returned (s : State) := runDecoded finish s

theorem release_frame (s : State) : returned s =
    Crypto.BlsHashToG2Point.ARM64.returned s := rfl

theorem finish_effect (origin s : State)
    (stack : s.sp = origin.sp - 96#64) (align : origin.spAligned = true)
    (live : s.status = .Running)
    (read : ∀ i : Fin 12, s.mem.canRead (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (saved : ∀ i : Fin 12, s.mem.read64 (origin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      origin.readReg64 (savedRegister i.val)) :
    Crypto.BlsHashToG2Point.ARM64.Returned origin s := by
  exact Crypto.BlsHashToG2Point.ARM64.finish_effect _ _ stack align live read saved

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem finish_code : finish = release ∧ finish <:+: code := by decide +kernel

#print axioms release_frame
#print axioms finish_effect
#print axioms finish_code

end Crypto.Kzg.VerifyImpl.ARM64

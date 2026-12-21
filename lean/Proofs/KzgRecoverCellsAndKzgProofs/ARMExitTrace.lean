import Proofs.KzgRecoverCellsAndKzgProofs.ARMDenial
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 14400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ExitTrace

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave frameBase)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents)

def Readable (s : State) :=
  ((frameBase .recover s &&& 15#64) == 0#64) = true ∧
  ∀ i : Fin 12, s.mem.canRead (frameBase .recover s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem return_events (s : State) (read : Readable s) :
    decodedEvents (leave .recover) s =
      frameReturnEvents s.pc s.sp 96#64 (s.mem.read64 (s.sp + 8#64)) :=
  restore_code_events s _ read.1 read.2

#print axioms return_events
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ExitTrace

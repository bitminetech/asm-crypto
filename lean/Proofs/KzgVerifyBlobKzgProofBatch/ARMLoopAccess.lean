import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopState
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.ARM64.Linked (LinkedExecution)



theorem keeps_image (l : Loop) (s : State) {base : BitVec 64} {p : Placement}
    (code : (Calls.program p base).CodeLoaded s.mem) :
    (Calls.program p base).CodeLoaded (runDecoded (test l) s).mem ∧
    (Calls.program p base).CodeLoaded (runDecoded (back l) s).mem := by
  rw [branch,advance]
  exact ⟨code,code⟩

#print axioms keeps_image
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops

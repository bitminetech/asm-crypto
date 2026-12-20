import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.ARM64.Linked (LinkedExecution)

theorem placed (k : Check) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) (armFailure k).pc (test k) = true ∧
    checkStraightLine (Calls.program p) (armFailure k).fail (exitOps k) = true := by
  have all : (arm64ShaCalls).all (fun q =>
      checkStraightLine (Calls.program q) (armFailure k).pc (test k) &&
      checkStraightLine (Calls.program q) (armFailure k).fail (exitOps k)) = true := by
    cases k <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject

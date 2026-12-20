import Proofs.KzgVerifyBlobKzgProofBatch.X86RejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

theorem placed (adx : Bool) (k : Check) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (x86Failure k).pc (test k) = true ∧
    Block.checkSequence (Calls.bytes adx p) (x86Failure k).fail (exitOps k) = true := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (x86Failure k).pc (test k) &&
      Block.checkSequence (Calls.bytes adx q) (x86Failure k).fail (exitOps k)) = true := by
    cases adx <;> cases k <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject

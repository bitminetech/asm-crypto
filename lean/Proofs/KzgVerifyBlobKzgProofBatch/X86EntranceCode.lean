import Proofs.KzgBatchImages.X86ShortReturn
import Proofs.KzgBatchImages.X86Lengths
import Proofs.KzgBatchImages.X86Trace
import Proofs.KzgVerifyBlobKzgProofBatch.X86SuccessReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)

inductive Part where
  | save | capacity | keys | proofs | short | bad

def offset : Part → Nat
  | .save => 0
  | .capacity => 27
  | .keys => 49
  | .proofs => 59
  | .short => 2288
  | .bad => 2308

def block : Part → List Instr
  | .save => startCode .blob
  | .capacity => guardOps true
  | .keys => Crypto.Kzg.BatchImages.X86_64.Lengths.ops .blobCommitments
  | .proofs => Crypto.Kzg.BatchImages.X86_64.Lengths.ops .blobProofs
  | .short => reportShort :: leave .blob
  | .bad => Crypto.Kzg.BatchImages.X86_64.Lengths.report :: leave .blob

def checked (adx : Bool) (p : Placement) (k : Part) :=
  Block.checkSequence (Calls.bytes adx p) (offset k) (block k)

theorem placed (k : Part) (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    checked adx p k = true := by
  have all : (Calls.profiles adx).all (fun q => checked adx q k) = true := by
    cases adx <;> cases k <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

#print axioms placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance

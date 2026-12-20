import Proofs.KzgBatchImages.ARMShortReturn
import Proofs.KzgBatchImages.ARMLengths
import Proofs.KzgBatchImages.ARMTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)

inductive Part where
  | save | capacity | keys | proofs | short | bad

def offset : Part → Nat
  | .save => 0
  | .capacity => 48
  | .keys => 68
  | .proofs => 80
  | .short => 1464
  | .bad => 1500

def block : Part → List Instr
  | .save => startCode .blob
  | .capacity => guardOps true
  | .keys => Crypto.Kzg.BatchImages.ARM64.Lengths.ops .blobCommitments
  | .proofs => Crypto.Kzg.BatchImages.ARM64.Lengths.ops .blobProofs
  | .short => reportShort :: leave .blob
  | .bad => Crypto.Kzg.BatchImages.ARM64.Lengths.report :: leave .blob

def checked (p : Placement) (k : Part) :=
  checkStraightLine (Calls.program p) (offset k) (block k)

theorem placed (k : Part) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p k = true := by
  have all : (arm64ShaCalls).all (fun q => checked q k) = true := by
    cases k <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

#print axioms placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance

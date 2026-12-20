import Proofs.KzgBatchImages.RISCVShortReturn
import Proofs.KzgBatchImages.RISCVLengths
import Proofs.KzgBatchImages.RISCVTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessReturn

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)

inductive Part where
  | save | capacity | keys | proofs | short | bad

def offset : Part → Nat
  | .save => 0
  | .capacity => 38
  | .keys => 56
  | .proofs => 64
  | .short => 1276
  | .bad => 1308

def block : Part → List Op
  | .save => startCode .blob
  | .capacity => ops true
  | .keys => Crypto.Kzg.BatchImages.RISCV64.Lengths.ops .blobCommitments
  | .proofs => Crypto.Kzg.BatchImages.RISCV64.Lengths.ops .blobProofs
  | .short => reportShort :: leave .blob
  | .bad => Crypto.Kzg.BatchImages.RISCV64.Lengths.report :: leave .blob

def checked (p : Placement) (k : Part) :=
  Placed.checkFragment p (offset k) ((block k).map lower)

theorem placed (k : Part) {p : Placement} (profile : p ∈ riscvShaCalls) :
    checked p k = true := by
  have all : (riscvShaCalls).all (fun q => checked q k) = true := by
    cases k <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

#print axioms placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance

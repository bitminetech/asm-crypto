import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Table (Prefix)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (commitmentData commitmentTable)

variable {u : State} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem second (d : Sum.Done c l v p a u s)
    (data : Linear.Data .commitments l v a s.mem)
    (read : Read .commitments s) (write : Store (runDecoded (fetch .commitments) s)) :
    Setup c .commitments l v a u s := by
  have b := d.bank
  have pt : word s 16 = (Columns.area l v 2).base := by
    rw [word,b.sp]
    exact b.columns 2
  have sc : word s 48 = (Columns.area l v 6).base := by
    rw [word,b.sp]
    exact b.columns 6
  have n : word s 88 = BitVec.ofNat 64 a.points.size := by
    rw [word,b.sp,d.totals.batch.keys]
    exact b.retained
  have pte := pt.trans (commitmentData l v a.points.size).symm
  have sce := sc.trans (commitmentTable l v a.points.size).symm
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,read,write⟩,b.room.space,b.sp,pte,sce,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms second
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination

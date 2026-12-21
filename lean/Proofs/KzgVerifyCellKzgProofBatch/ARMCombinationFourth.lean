import Proofs.KzgVerifyCellKzgProofBatch.LinearScaled
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleJourney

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
open Linear (scaleData scaleTable)

variable {u : State} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem fourth (d : Scale.Done c l v p a es u s)
    (data : Linear.Data .scaled l v a s.mem)
    (read : Read .scaled s) (write : Store (runDecoded (fetch .scaled) s)) :
    Setup c .scaled l v a u s := by
  have b := d.bank
  have pt : word s 24 = (Columns.area l v 3).base := by
    rw [word,b.sp]
    exact b.columns 3
  have sc : word s 64 = (Columns.area l v 8).base := by
    rw [word,b.sp]
    exact b.columns 8
  have n : s.readReg64 .x26 = BitVec.ofNat 64 v.commitments.size := by
    rw [← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pte := pt.trans (congrArg Region.base (scaleData l v a.points.size)).symm
  have sce := sc.trans (congrArg Region.base (scaleTable l v a.points.size)).symm
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,read,write⟩,b.room.space,b.sp,pte,sce,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms fourth
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination

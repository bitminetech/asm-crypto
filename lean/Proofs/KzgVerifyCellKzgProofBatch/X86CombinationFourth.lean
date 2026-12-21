import Proofs.KzgVerifyCellKzgProofBatch.LinearScaled
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleJourney

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Table (Prefix)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (scaleData scaleTable)

variable {u : Cpu} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem fourth (d : Scale.Done c l v p a es u s)
    (data : Linear.Data .scaled l v a (byteView s.mem))
    (rights : Grants c .scaled s)
    (target : canonical (CellRoutine.target (call .scaled) c.base) = true)
    (push : PermittedAccesses c.auth (args .scaled s) (Calls.call (call .scaled))
      (Calls.callPush (args .scaled s))) :
    Setup c .scaled l v a u s := by
  have b := d.bank
  have pt : word s 24 = (Columns.area l v 3).base := by
    rw [word,b.sp,byteView_read64]
    exact b.columns 3
  have sc : word s 64 = (Columns.area l v 8).base := by
    rw [word,b.sp,byteView_read64]
    exact b.columns 8
  have n : Rows.count s = BitVec.ofNat 64 v.commitments.size := by
    rw [← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pte := pt.trans (congrArg Region.base (scaleData l v a.points.size)).symm
  have sce := sc.trans (congrArg Region.base (scaleTable l v a.points.size)).symm
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp,byteView_read64]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,rights,target,push⟩,b.room.space,b.sp,pte,sce,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms fourth
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination

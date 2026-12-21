import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.X86SumLoop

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
open Linear (commitmentData commitmentTable)

variable {u : Cpu} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem second (d : Sum.Done c l v p a u s)
    (data : Linear.Data .commitments l v a (byteView s.mem))
    (rights : Grants c .commitments s)
    (target : canonical (CellRoutine.target (call .commitments) c.base) = true)
    (push : PermittedAccesses c.auth (args .commitments s) (Calls.call (call .commitments))
      (Calls.callPush (args .commitments s))) :
    Setup c .commitments l v a u s := by
  have b := d.bank
  have pt : word s 16 = (Columns.area l v 2).base := by
    rw [word,b.sp,byteView_read64]
    exact b.columns 2
  have sc : word s 48 = (Columns.area l v 6).base := by
    rw [word,b.sp,byteView_read64]
    exact b.columns 6
  have n : word s 88 = BitVec.ofNat 64 a.points.size := by
    rw [word,b.sp,d.totals.batch.keys,byteView_read64]
    exact b.retained
  have pte := pt.trans (commitmentData l v a.points.size).symm
  have sce := sc.trans (commitmentTable l v a.points.size).symm
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp,byteView_read64]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,rights,target,push⟩,b.room.space,b.sp,pte,sce,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms second
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination

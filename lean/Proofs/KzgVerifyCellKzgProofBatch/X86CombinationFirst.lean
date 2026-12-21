import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationSetup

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
open Linear (proofData proofTable buffer)

variable {u : Cpu} {p : Prefix} {x : Fr}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem first_slots (b : Powers.Bank l v (stack u) p s) :
    word s 24 = (Columns.area l v 3).base ∧
    word s 40 = (Columns.area l v 5).base ∧
    word s 80 = (Linear.pool l v).base := by
  have slot (i : Fin 11) :
      word s (BitVec.ofNat 64 (8 * i.val)) = (Columns.area l v i.val).base := by
    have eq := b.slots.pointers i
    rw [← byteView_read64] at eq
    rw [word,b.sp]
    exact eq
  exact ⟨slot 3,slot 5,(slot 10).trans (buffer l v)⟩

theorem first (d : Powers.Done c l v (stack u) p x s)
    (data : Linear.Data .proofs l v a (byteView s.mem))
    (rights : Grants c .proofs s)
    (target : canonical (CellRoutine.target (call .proofs) c.base) = true)
    (push : PermittedAccesses c.auth (args .proofs s) (Calls.call (call .proofs))
      (Calls.callPush (args .proofs s))) :
    Setup c .proofs l v a u s := by
  have b := d.bank
  obtain ⟨pt,sc,buf⟩ := first_slots b
  have n : Rows.count s = BitVec.ofNat 64 v.commitments.size := by
    rw [← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pte := congrArg Region.base (proofData l v a.points.size)
  have sce := congrArg Region.base (proofTable l v a.points.size)
  refine ⟨⟨d.pc,d.image,d.live,rights,target,push⟩,b.room.space,b.sp,
    pt.trans pte.symm,sc.trans sce.symm,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms first_slots
#print axioms first
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination

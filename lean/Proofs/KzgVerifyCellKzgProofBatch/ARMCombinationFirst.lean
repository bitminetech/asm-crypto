import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationSetup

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
open Linear (proofData proofTable buffer)

variable {u : State} {p : Prefix} {x : Fr}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem first_slots (b : Powers.Bank l v (stack u) p s) :
    word s 24 = (Columns.area l v 3).base ∧
    word s 40 = (Columns.area l v 5).base ∧
    word s 80 = (Linear.pool l v).base := by
  have slot (i : Fin 11) :
      word s (BitVec.ofNat 64 (8 * i.val)) = (Columns.area l v i.val).base := by
    have eq := b.slots.pointers i
    rw [word,b.sp]
    exact eq
  exact ⟨slot 3,slot 5,(slot 10).trans (buffer l v)⟩

theorem first (d : Powers.Done c l v (stack u) p x s)
    (data : Linear.Data .proofs l v a s.mem)
    (read : Read .proofs s) (write : Store (runDecoded (fetch .proofs) s)) :
    Setup c .proofs l v a u s := by
  have b := d.bank
  obtain ⟨pt,sc,buf⟩ := first_slots b
  have n : s.readReg64 .x26 = BitVec.ofNat 64 v.commitments.size := by
    rw [← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pte := congrArg Region.base (proofData l v a.points.size)
  have sce := congrArg Region.base (proofTable l v a.points.size)
  refine ⟨⟨d.pc,d.image,d.live,read,write⟩,b.room.space,b.sp,
    pt.trans pte.symm,sc.trans sce.symm,?_,buf,n,data⟩
  rw [dest,b.work,BitVec.add_assoc]
  rfl

#print axioms first_slots
#print axioms first
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination

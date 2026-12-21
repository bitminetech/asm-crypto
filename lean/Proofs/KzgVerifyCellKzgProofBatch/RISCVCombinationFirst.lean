import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (Access)

variable {c : Context} {k : Linear} {s t : CPU} {v : Input} {l : Layout} {a : Values}

open Table (Prefix)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (proofData proofTable buffer)
open VerifyBlobKzgProofBatch.StackSlots (same other)

variable {u : CPU} {p : Prefix} {x : Fr}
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

theorem first_frame (b : Powers.Bank l v (stack u) p s) :
    Layout.StackOnly (stack u) s.mem (before .proofs s).mem := by
  rw [before,(initial_effect s).2.2.2.2.2.2.2,b.sp]
  exact b.room.localWrite _ _ _ (by decide)

theorem first_load (s : CPU) (off : Address) (lt : off.toNat ≤ 72) :
    word (before .proofs s) off = word s off := by
  obtain ⟨_,sp,_,_,_,_,_,mem⟩ := initial_effect s
  rw [before,word,word,sp,mem]
  apply other
  intro i
  rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have := i.isLt
  omega

theorem first (d : Powers.Done c l v (stack u) p x s)
    (data : Linear.Data .proofs l v a s.mem)
    (ok : Values.Valid v cs es ps a) (rights : Grants c .proofs s) :
    Setup c .proofs l v a u s := by
  have b := d.bank
  obtain ⟨pt,sc,buf⟩ := first_slots b
  have n : s.reg 24 = BitVec.ofNat 64 v.commitments.size := by
    rw [← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pte := congrArg Region.base (proofData l v a.points.size)
  have sce := congrArg Region.base (proofTable l v a.points.size)
  have slot := Linear.countSlot b.room 80 (by decide)
  obtain ⟨_,sp,_,rb,sz,work,_,mem⟩ := initial_effect s
  refine ⟨⟨d.pc,d.image,rights⟩,b.room.space,b.sp,?_,?_,?_,rb.trans buf,?_,?_,?_,?_,
    data.stack ok b.room.space (first_frame b)⟩
  · exact (first_load s 24 (by decide)).trans (pt.trans pte.symm)
  · exact (first_load s 40 (by decide)).trans (sc.trans sce.symm)
  · rw [dest,before,work,b.work,BitVec.add_assoc]
    rfl
  · change (execute initial s).reg 20 = _
    rw [sz,n,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  · rw [countPtr,before,sp,b.sp]
    exact slot.1
  · rw [countPtr,before,sp,b.sp]
    exact slot.2.2
  · rw [countPtr,before,sp,mem,same]
    exact n

#print axioms first_slots
#print axioms first_frame
#print axioms first_load
#print axioms first
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination

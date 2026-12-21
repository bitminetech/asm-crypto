import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumLoop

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
open Linear (commitmentData commitmentTable)
open VerifyBlobKzgProofBatch.StackSlots (same other)

variable {u : CPU} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem second (d : Sum.Done c l v p a u s)
    (data : Linear.Data .commitments l v a s.mem)
    (rights : Grants c .commitments s) :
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
  have beforeEq : before .commitments s = s := rfl
  have slot := Linear.countSlot b.room 88 (by decide)
  refine ⟨⟨d.pc,d.image,rights⟩,b.room.space,b.sp,pte,sce,?_,b.buffer,b.extent,?_,?_,n,data⟩
  · rw [dest,beforeEq,b.work,BitVec.add_assoc];rfl
  · rw [countPtr,beforeEq,b.sp];exact slot.1
  · rw [countPtr,beforeEq,b.sp];exact slot.2.2

#print axioms second
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination

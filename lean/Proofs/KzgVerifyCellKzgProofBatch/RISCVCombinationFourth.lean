import Proofs.KzgVerifyCellKzgProofBatch.LinearScaled
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleJourney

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
open Linear (scaleData scaleTable)
open VerifyBlobKzgProofBatch.StackSlots (same other)

variable {u : CPU} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem fourth (d : Scale.Done c l v p a es u s)
    (data : Linear.Data .scaled l v a s.mem)
    (rights : Grants c .scaled s) :
    Setup c .scaled l v a u s := by
  have b := d.bank
  have pt : word s 24 = (Columns.area l v 3).base := by
    rw [word,b.sp]
    exact b.columns 3
  have sc : word s 64 = (Columns.area l v 8).base := by
    rw [word,b.sp]
    exact b.columns 8
  have n := b.repeated
  have pte := pt.trans (congrArg Region.base (scaleData l v a.points.size)).symm
  have sce := sc.trans (congrArg Region.base (scaleTable l v a.points.size)).symm
  have beforeEq : before .scaled s = s := rfl
  have slot := Linear.countSlot b.room 80 (by decide)
  refine ⟨⟨d.pc,d.image,rights⟩,b.room.space,b.sp,pte,sce,?_,b.buffer,b.extent,?_,?_,?_,data⟩
  · rw [dest,beforeEq,b.work,BitVec.add_assoc];rfl
  · rw [countPtr,beforeEq,b.sp];exact slot.1
  · rw [countPtr,beforeEq,b.sp];exact slot.2.2
  · rw [countPtr,beforeEq,b.sp];exact n

#print axioms fourth
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination

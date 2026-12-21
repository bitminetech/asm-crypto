import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegratePair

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
open VerifyBlobKzgProofBatch.StackSlots (same other)

variable {u : CPU} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem third (d : Integrate.Done c l v p a es u s)
    (key : s.reg 9 = l.settings)
    (acc : s.reg 26 = (Accumulator.area l v).base)
    (valid : (Region.mk (c.base + 1400#64) 8).Valid)
    (free : (Region.mk (c.base + 1400#64) 8).Disjoint (l.scratch v))
    (size : s.mem.read64 (c.base + 1400#64) = 64)
    (data : Linear.Data .interpolant l v a s.mem)
    (rights : Grants c .interpolant s) :
    Setup c .interpolant l v a u s := by
  have b := d.bank
  have early : before .interpolant s = s := rfl
  have slot : countPtr (before .interpolant s) .interpolant = c.base + 1400#64 := by
    rw [countPtr,early,d.pc,BitVec.add_assoc];rfl
  refine ⟨⟨d.pc,d.image,rights⟩,b.room.space,b.sp,?_,acc,?_,b.buffer,b.extent,?_,?_,?_,data⟩
  · rw [points,early,key];rfl
  · rw [dest,early,b.work,BitVec.add_assoc];rfl
  · rw [slot];exact valid
  · rw [slot];exact free
  · rw [early] at slot ⊢
    rw [slot];exact size

#print axioms third
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination

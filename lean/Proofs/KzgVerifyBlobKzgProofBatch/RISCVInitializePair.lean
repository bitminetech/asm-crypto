import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)



attribute [local irreducible] loadedArgs scaled stored cpu
variable {ctx : Context} {s t : CPU}

theorem Start.trace (h : Start ctx s) (g : Start ctx t)
    (sp : s.reg 2 = t.reg 2) (b : s.reg 11 = t.reg 11)
    (k : s.reg 12 = t.reg 12) (p : s.reg 13 = t.reg 13) :
    log s = log t := by
  exact h.toStep.trace g.toStep sp b k p

theorem Start.pair (h : Start ctx s) (g : Start ctx t)
    (same : Entrance.snapshot s = Entrance.snapshot t) :
    ∃ e : Events, e.length = 29 ∧
      Path ctx.profile ctx.base s e (cpu s) ∧
      Path ctx.profile ctx.base t e (cpu t) := by
  have tr := h.trace g (congrArg Entrance.Snapshot.stack same)
    (congrArg Entrance.Snapshot.blobs same) (congrArg Entrance.Snapshot.keys same)
    (congrArg Entrance.Snapshot.proofs same)
  refine ⟨_,length s,h.run,?_⟩
  rw [tr]
  exact g.run

#print axioms Start.trace
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize

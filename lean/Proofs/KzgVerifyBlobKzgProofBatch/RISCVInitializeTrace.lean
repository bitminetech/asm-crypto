import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFinish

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


open Crypto.BlsXmd.RISCV64 (add ld)
open Crypto.RISCV64 (Width)

theorem Step.pair {ctx : Context} {s t : CPU} (h : Step ctx s) (g : Step ctx t)
    (sp : s.reg 2 = t.reg 2) (b : s.reg 11 = t.reg 11)
    (k : s.reg 12 = t.reg 12) (p : s.reg 13 = t.reg 13) :
    ∃ e : Events, e.length = 29 ∧ Path ctx.profile ctx.base s e (cpu s) ∧
      Path ctx.profile ctx.base t e (cpu t) := by
  refine ⟨_,length s,h.run,?_⟩
  rw [h.trace g sp b k p]
  exact g.run

#print axioms Step.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize

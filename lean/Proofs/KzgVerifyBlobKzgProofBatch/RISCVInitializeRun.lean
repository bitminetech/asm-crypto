import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStages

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

theorem Start.keep (h : Start ctx s) : Keep (loadedArgs s) (cpu s) :=
  (h.strides.1.trans h.slots.1).trans h.finish.1

theorem Start.pcAtLoop (h : Start ctx s) :
    (cpu s).pc = ctx.base + 166#64 := by
  rw [h.finish.2.1,h.slots.2.2.1,h.strides.2.2.1,h.payload.2.2.2.2.2.2.2.2.1,h.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.stack (h : Start ctx s) : (cpu s).reg 2 = s.reg 2 :=
  h.keep.1.trans h.payload.1

theorem Start.count (h : Start ctx s) : (cpu s).reg 23 = s.reg 23 :=
  h.keep.2.2.2.2.2.2.2.trans h.payload.2.2.2.2.2.2.2.1

theorem Start.zero (h : Start ctx s) : Loops.index .validate (cpu s) = 0 := h.finish.2.2.2.2.2.2.1

theorem Start.run (h : Start ctx s) :
    Path ctx.profile ctx.base s (log s) (cpu s) :=
  h.toStep.run

#print axioms Start.keep
#print axioms Start.pcAtLoop
#print axioms Start.stack
#print axioms Start.count
#print axioms Start.zero
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize

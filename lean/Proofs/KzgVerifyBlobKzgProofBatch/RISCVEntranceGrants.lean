import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceHeaders

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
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

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (site)

variable {ctx : Context} {v : Input} {s t : CPU} {proof : Bool} {k : Part}

def Grant (k : Part) (s : CPU) := DataGrants ((block k).map lower) s

theorem Headers.step (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset k))
    (grants : Grant k t) : Step ctx k t := by
  have same := p.mem.trans h.toSave.preserves.mem.symm
  refine ⟨pos,h.profile,⟨?_,?_⟩,⟨h.executable.align,?_⟩,grants⟩
  · have src := h.installed.bytes
    unfold Calls.readCode at src ⊢
    rw [same]
    exact src
  · rw [same]
    exact h.installed.readOnly
  · rw [same]
    exact h.executable.executable

theorem Headers.guard (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset .capacity))
    (grants : Grant .capacity t) : Capacity ctx v t := by
  refine ⟨h.step p pos grants,h.fits p,(congrArg BitVec.toNat p.count).trans h.blobs,?_⟩
  · rw [p.capacity]
    exact h.scratch

theorem Headers.compare (h : Headers ctx v s) (p : Preserved s t) (proof : Bool)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset (part proof)))
    (grants : Grant (part proof) t) : Length ctx v proof t := by
  refine ⟨h.step p pos grants,h.expected p proof,h.value p proof⟩

theorem Headers.exit (h : Headers ctx v s) (p : Preserved s t) (short : Bool)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset (exitPart short)))
    (grants : Grant (exitPart short) t) : Early ctx short t := by
  refine ⟨h.step p pos grants⟩

#print axioms Headers.step
#print axioms Headers.guard
#print axioms Headers.compare
#print axioms Headers.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance

import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFront
import Proofs.KzgVerifyBlobKzgProofBatch.StackSlots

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

open Crypto.Baseline (Address Region)
open StackSlots (Preserved)


theorem Start.localWrites (h : Start ctx s) :
    Preserved (s.reg 2) 48 s.mem (cpu s).mem := by
  rw [h.finish.2.2.2.2.2.2.2,h.slots.2.1]
  simp only [slotMem,h.slots.1.1,h.strides.1.1,h.payload.1,h.strides.2.1,h.payload.2.2.2.2.2.2.2.2.2]
  repeat' refine Preserved.write ?_ _ _ (by decide)
  exact fun _ _ => rfl

theorem Start.preserve (h : Start ctx s) {r : Region}
    (valid : (⟨s.reg 2,48⟩ : Region).Valid)
    (away : (⟨s.reg 2,48⟩ : Region).Disjoint r) :
    BlsMillerLoop.Unchanged s.mem (cpu s).mem r :=
  fun q hit => h.localWrites.outside valid q (fun loc => away q ⟨loc,hit⟩)

theorem Start.contents (h : Start ctx s) {l : Caller.Layout} {v : Input}
    (data : Caller.Contents l v s.mem) (valid : Caller.Valid l v)
    (room : (⟨s.reg 2,48⟩ : Region).Valid)
    (inputs : ∀ i, (⟨s.reg 2,48⟩ : Region).Disjoint (l.source i))
    (scratch : (⟨s.reg 2,48⟩ : Region).Disjoint (l.scratch v)) :
    Caller.Contents l v (cpu s).mem :=
  data.keep valid (fun i => h.preserve room (inputs i))
    ((h.preserve room scratch).sub valid.header_in)

#print axioms Start.localWrites
#print axioms Start.preserve
#print axioms Start.contents
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize

import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationStack
import Proofs.KzgVerifyBlobKzgProofBatch.CallerChildren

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


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : CPU} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion frame_base_end)
variable {i : Nat}

theorem Setup.pointFrame (h : Setup ctx l v s) (proof : Bool) :
    Validate.Frame (((l.buffers v).layout v i).row.point
      (if proof then (l.buffers v).proofs else (l.buffers v).commitments) proof) (frame s).child := by
  have fits : 2880 ≤ (frame s).depth := (by decide : 2880 ≤ 3904)
  exact ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits⟩

theorem Setup.parseFrame (h : Setup ctx l v s) :
    Parse.Frame ((l.buffers v).layout v i).row (frame s).child := by
  have fits : 336 ≤ (frame s).depth := (by decide : 336 ≤ 3904)
  exact ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits,
    h.space.childInput fits .blobs h.space.valid.blobs.inside⟩

theorem Setup.hashFrame (h : Setup ctx l v s) (ok : (l.buffers v).Valid v)
    (lt : i < v.blobs.size) :
    Hash.Ready ((l.buffers v).layout v i) (frame s).child 592 :=
  h.space.hash ok lt (by decide : 592 ≤ 3904)

theorem Setup.evalFrame (h : Setup ctx l v s)
    (align : (s.reg 2).toNat % 16 = 0) (stack : t.reg 2 = (frame s).child) :
    800 ≤ (frame s).child.toNat ∧
    (Evaluate.RISCV64.layoutAt t).low.toNat % 16 = 0 ∧
    (Evaluate.RISCV64.layoutAt t).area.Disjoint (l.scratch v) := by
  have fits : 800 ≤ (frame s).depth := (by decide : 800 ≤ 3904)
  have room := fits.trans (Stack.available h.space.room)
  refine ⟨room,?_,?_⟩
  · change (t.reg 2 - 208#64).toNat % 16 = 0
    rw [stack]
    have enough := h.space.room
    change 4064 ≤ (s.reg 2).toNat at enough
    change (s.reg 2 - 160#64 - 0#64 - 208#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := (s.reg 2).isLt
    omega
  · change (stackRegion (t.reg 2) 800).Disjoint _
    rw [stack]
    exact h.space.scratchChild fits

#print axioms Setup.pointFrame
#print axioms Setup.parseFrame
#print axioms Setup.hashFrame
#print axioms Setup.evalFrame
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize

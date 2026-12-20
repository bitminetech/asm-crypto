import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationStack
import Proofs.KzgVerifyBlobKzgProofBatch.CallerChildren

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion frame_base_end)
variable {i : Nat}

theorem Setup.pointFrame (h : Setup ctx l v s) (proof : Bool) :
    Validate.Frame (((l.buffers v).layout v i).row.point
      (if proof then (l.buffers v).proofs else (l.buffers v).commitments) proof) (frame s).child := by
  have fits : 2736 ≤ (frame s).depth := (by decide : 2736 ≤ 3856)
  refine ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits,?_⟩
  have need : 2640 ≤ (frame s).depth := by exact (by decide : 2640 ≤ 3856)
  cases proof
  · exact h.space.childInput need .commitments h.space.valid.commitments.inside
  · exact h.space.childInput need .proofs h.space.valid.proofs.inside

theorem Setup.parseFrame (h : Setup ctx l v s) :
    Parse.Frame ((l.buffers v).layout v i).row (frame s).child := by
  have fits : 224 ≤ (frame s).depth := (by decide : 224 ≤ 3856)
  exact ⟨fits.trans (Stack.available h.space.room),h.space.scratchChild fits,
    h.space.childInput fits .blobs h.space.valid.blobs.inside⟩

theorem Setup.hashFrame (h : Setup ctx l v s) (ok : (l.buffers v).Valid v)
    (lt : i < v.blobs.size) :
    Hash.Ready ((l.buffers v).layout v i) (frame s).child 512 :=
  h.space.hash ok lt (by decide : 512 ≤ 3856)

theorem Setup.evalFrame (h : Setup ctx l v s)
    (align : (s.sp).toNat % 16 = 0) (stack : t.sp = (frame s).child) :
    624 ≤ (frame s).child.toNat ∧
    (Evaluate.ARM64.layoutAt t).low.toNat % 16 = 0 ∧
    (Evaluate.ARM64.layoutAt t).area.Disjoint (l.scratch v) := by
  have fits : 624 ≤ (frame s).depth := (by decide : 624 ≤ 3856)
  have room := fits.trans (Stack.available h.space.room)
  refine ⟨room,?_,?_⟩
  · change (t.sp - 160#64).toNat % 16 = 0
    rw [stack]
    have enough := h.space.room
    change 4032 ≤ (s.sp).toNat at enough
    change (s.sp - 176#64 - 0#64 - 160#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := (s.sp).isLt
    omega
  · change (stackRegion (t.sp) 624).Disjoint _
    rw [stack]
    exact h.space.scratchChild fits

#print axioms Setup.pointFrame
#print axioms Setup.parseFrame
#print axioms Setup.hashFrame
#print axioms Setup.evalFrame
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize

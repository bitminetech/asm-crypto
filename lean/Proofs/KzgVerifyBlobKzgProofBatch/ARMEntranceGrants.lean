import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceHeaders

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.BatchImages.ARM64.Lengths (site)

variable {ctx : Context} {v : Input} {s t : State} {proof : Bool} {k : Part}

theorem Headers.step (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset k)) : Step ctx k t := by
  exact ⟨pos,h.profile,by rw [p.mem];exact h.installed⟩

theorem Headers.guard (h : Headers ctx v s) (p : Preserved s t)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset .capacity)) : Capacity ctx v t := by
  refine ⟨h.step p pos,h.fits p,(congrArg BitVec.toNat p.count).trans h.blobs,?_,
    p.alive,?_⟩
  · rw [p.capacity]
    exact h.scratch
  · change t.mem.canRead (snapshot t).scratch 8 = true
    rw [p.mem,p.args]
    exact h.capRead

theorem Headers.compare (h : Headers ctx v s) (p : Preserved s t) (proof : Bool)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset (part proof))) : Length ctx v proof t := by
  refine ⟨h.step p pos,h.expected p proof,h.value p proof,p.alive,?_⟩
  cases proof
  · change t.mem.canRead ((snapshot t).keys + 16) 8 = true
    rw [p.mem,p.args]
    exact h.keyRead
  · change t.mem.canRead ((snapshot t).proofs + 16) 8 = true
    rw [p.mem,p.args]
    exact h.proofRead

theorem Headers.exit (h : Headers ctx v s) (p : Preserved s t) (short : Bool)
    (pos : t.pc = ctx.base + BitVec.ofNat 64 (offset (exitPart short))) : Early ctx short t := by
  refine ⟨h.step p pos,p.alive,?_⟩
  have sp : t.sp = s.sp - 176#64 := congrArg Snapshot.stack p.args
  have frame : frameBase .blob t = s.sp - 96#64 := by
    simp only [frameBase,sp]
    bv_omega
  unfold Reject.Readable
  rw [frame,p.mem,h.savedAligned]
  exact ⟨rfl,h.restore⟩

#print axioms Headers.step
#print axioms Headers.guard
#print axioms Headers.compare
#print axioms Headers.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance

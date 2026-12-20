import Proofs.KzgVerifyBlobKzgProofBatch.CallerProgress

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion frame_base_end)
open Crypto.Kzg.BatchImages.Workspace (blobData Ready Usable)

variable {k : Stack} {l : Layout} {v : Input} {d len : Nat} {q : Address}

/-- A nested frame can include the return address pushed by x86 CALL. -/
theorem window (fit : k.fits) (depth : d ≤ k.depth) (size : len ≤ d + k.link)
    (hit : (⟨k.child - BitVec.ofNat 64 d,len⟩ : Region).Contains q) :
    (stackRegion k.child d).Contains q ∨ k.returnSlot.Contains q := by
  have endAt := frame_base_end k.child d (depth.trans (Stack.available fit))
  change (k.child - BitVec.ofNat 64 d).toNat ≤ q.toNat ∧
    q.toNat < (k.child - BitVec.ofNat 64 d).toNat + len at hit
  change ((k.child - BitVec.ofNat 64 d).toNat ≤ q.toNat ∧
    q.toNat < (k.child - BitVec.ofNat 64 d).toNat + d) ∨
    (k.child.toNat ≤ q.toNat ∧ q.toNat < k.child.toNat + k.link)
  omega

theorem Space.window (h : Space l v k) (depth : d ≤ k.depth) (size : len ≤ d + k.link) :
    (⟨k.child - BitVec.ofNat 64 d,len⟩ : Region).Disjoint (l.scratch v) := by
  intro q hit
  rcases Caller.window h.room depth size hit.1 with a|b
  · exact h.scratchChild depth q ⟨a,hit.2⟩
  · exact h.linkScratch q ⟨b,hit.2⟩

theorem digestSlot (h : Ready (l.scratch v) v.capacity v.blobs.size) :
    Usable (l.scratch v) (blobData v.blobs.size + (56 + 160*v.blobs.size)) 32 := by
  have := h.space
  apply h.usable <;> unfold blobData <;> omega

theorem randomSlot (h : Ready (l.scratch v) v.capacity v.blobs.size) :
    Usable (l.scratch v) 524288 32 := by
  have := h.space
  apply h.usable <;> omega

#print axioms window
#print axioms Space.window
#print axioms digestSlot
#print axioms randomSlot
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller

import Proofs.KzgVerifyBlobKzgProofBatch.CallerWindow
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (frame_base_end stackRegion)
open Crypto.Kzg.BatchImages.Workspace (Ready blobData)

theorem random_digest {r : Region} {cap n : Nat} (ready : Ready r cap n) :
    (Transcript.randomSlot r).Disjoint (Transcript.digest r n) := by
  have := ready.space
  exact Crypto.HMACSHA256.regionSlices_disjoint r (8+524288) 32
    (8+(blobData n + (56 + 160*n))) 32 ready.valid (by unfold blobData;omega)
      (by unfold blobData;omega)

theorem wideValid {k : Stack} {d len : Nat} (fit : k.fits)
    (depth : d ≤ k.depth) (size : len ≤ d + k.link) :
    (⟨k.child - BitVec.ofNat 64 d,len⟩ : Region).Valid := by
  have low := frame_base_end k.child d (depth.trans (Stack.available fit))
  have high := frame_base_end k.body k.link (Nat.le_trans (Nat.le_add_right _ _) (Stack.body_room fit))
  change k.child.toNat + k.link = k.body.toNat at high
  change (k.child - BitVec.ofNat 64 d).toNat + len ≤ 2^64
  have := k.body.isLt
  omega

#print axioms random_digest
#print axioms wideValid
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller

import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect
import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Kzg.BatchImages.Workspace (Ready blobData blobMsm)
open Weights (fill header_range headAddress)

variable {l : Layout} {v : Input} {k : Stack} {m t : Arm64.Memory}

theorem Space.fillHeader (space : Space l v k)
    (valid : (l.buffers v).Valid v) :
    Effect l v k m (fill (l.scratch v) v.blobs.size m) := by
  have ok := header_range valid.ready
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ away
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ ok.valid q away)

theorem confined (kept : ∀ q, ¬(((l.scratch v).Contains q ∧
    ¬(regionSlice (l.scratch v) 0 8).Contains q) ∨ (stackRegion k.child k.depth).Contains q) →
    t.cells q = m.cells q) (space : Space l v k) : Effect l v k m t := by
  refine ⟨?_,?_⟩
  · intro q hit
    apply kept
    rintro (work|stack)
    · apply work.2
      simpa [regionSlice,Layout.scratch,Layout.header] using hit
    · exact space.scratchChild (Nat.le_refl _) q ⟨stack,space.valid.header_in q hit⟩
  · intro q work _ stack
    exact kept q (fun bad => bad.elim (fun h => work h.1) stack)

#print axioms Space.fillHeader
#print axioms confined
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller

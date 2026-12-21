import Proofs.KzgVerifyCellKzgProofBatch.ARMParseWrites
import Proofs.KzgVerifyCellKzgProofBatch.CellImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

open Crypto.Kzg.BlobToPoly.ARM64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea frameArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {k m : Nat}

theorem Start.impact (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : State} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Table.ParseImpact (stack u) 224 (make l v k) s.mem z.mem := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  have frame : frameArea p.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 224 := by
    change frameArea (child c s) = _
    unfold frameArea
    rw [h.enter.2.1]
  refine ⟨by change 224 ≤ 3856; decide,?_⟩
  intro q away _ out
  rw [← frame] at away
  rw [← dest] at out
  have eq := done.output.frame q away out
  rw [← h.enter.2.2]
  exact eq

#print axioms Start.impact
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

import Proofs.KzgVerifyCellKzgProofBatch.RISCVParseWrites
import Proofs.KzgVerifyCellKzgProofBatch.CellImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {k m : Nat}

theorem Start.impact (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Table.ParseImpact (stack u) 336 (make l v k) s.mem z.mem := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  have frame : stackArea p.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 336 := by
    change stackArea (child c s) = _
    change Crypto.HMACSHA256.stackRegion ((child c s).reg 2) 336 = _
    rw [h.enter.2.1]
  refine ⟨by change 336 ≤ 3776; decide,?_⟩
  intro q away _ out
  rw [← frame] at away
  rw [← dest] at out
  have eq := done.output.frame q away out
  rw [← h.enter.2.2]
  exact eq

#print axioms Start.impact
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

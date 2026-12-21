import Proofs.KzgVerifyCellKzgProofBatch.ARMParsePair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

open Crypto.Kzg.BlobToPoly.ARM64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {k m : Nat}

theorem Start.writes (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : State} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    ∀ q, (l.scratch v).Contains q → ¬(make l v k).poly.Contains q →
      z.mem.cells q = s.mem.cells q := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  intro q hit out
  rw [← dest] at out
  have eq := done.output.frame q (fun bad => h.enter.1.away q ⟨bad,hit⟩) out
  rw [← h.enter.2.2]
  exact eq

#print axioms Start.writes
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

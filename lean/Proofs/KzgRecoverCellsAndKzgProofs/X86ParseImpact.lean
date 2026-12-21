import Proofs.KzgRecoverCellsAndKzgProofs.X86ParsePair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {k : Nat}

theorem Start.impact (h : Start c l v u s k) (ok : Ready v)
    (lt : k < v.cells.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Table.ParseImpact (stack u) 200 (make l v k) (byteView s.mem) (byteView z.mem) := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  have frame : stackArea p.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 200 := by
    change stackArea (child c s) = _
    unfold stackArea
    rw [h.enter.2.1]
  refine ⟨by change 200 ≤ 2352; decide,?_⟩
  intro q away link out
  rw [← frame] at away
  rw [← dest] at out
  have eq := done.output.frame q away out
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  have first := Crypto.BlsPairingCheck.outside_store (byteView s.mem) (c.base + 218#64)
    (a := (stack u).child) valid q link
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← h.enter.2.2]
  exact congrArg (fun b => some (none,b)) eq

#print axioms Start.impact
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse

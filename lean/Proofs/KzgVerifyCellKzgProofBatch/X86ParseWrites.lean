import Proofs.KzgVerifyCellKzgProofBatch.X86ParsePair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {k m : Nat}

theorem Start.writes (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    ∀ q, (l.scratch v).Contains q → ¬(make l v k).poly.Contains q →
      (byteView z.mem).cells q = (byteView s.mem).cells q := by
  let p := h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site
  have dest : outputArea p.cpu p.n = (make l v k).poly := by
    change outputArea (child c s) 64 = _
    unfold outputArea
    rw [h.enter.1.output]
    rfl
  intro q hit out
  rw [← dest] at out
  have eq := done.output.frame q (fun bad => h.enter.1.away q ⟨bad,hit⟩) out
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.space.room)
      (by change 3688 + 8 ≤ 3944; decide)
  have first := Crypto.BlsPairingCheck.outside_store (byteView s.mem) (c.base + 615#64)
    (a := (stack u).child) valid q (fun bad => h.space.scratch q ⟨Stack.link_in h.space.room q bad,hit⟩)
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← h.enter.2.2]
  exact congrArg (fun b => some (none,b)) eq

#print axioms Start.writes
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

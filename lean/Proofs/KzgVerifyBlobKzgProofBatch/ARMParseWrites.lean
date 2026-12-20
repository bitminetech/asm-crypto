import Proofs.KzgVerifyBlobKzgProofBatch.ARMParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Arm64 (State)
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.ARM64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.ARM64.Linked (LinkedExecution)

variable {s t : State}


theorem Start.writes (h : Start r p base s) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s)) {u : State} {events}
    (done : SerialResult (h.enter.2.1.invoke v site) u events) :
    ∀ q, r.scratch.Contains q → ¬r.poly.Contains q → u.mem.cells q = s.mem.cells q := by
  let c := h.enter.2.1.invoke v site
  have dest : outputArea c.cpu c.n = r.poly := by
    change outputArea (launch p base s) 4096 = _
    unfold outputArea
    rw [h.enter.2.1.output]
    rfl
  intro q hit out
  rw [← dest] at out
  have eq := done.output.frame q (fun bad => h.enter.2.1.away q ⟨bad,hit⟩) out
  rw [← h.enter.2.2.2]
  exact eq

#print axioms Start.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse

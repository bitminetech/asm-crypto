import Proofs.KzgVerifyBlobKzgProofBatch.X86ParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
open X86
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.X86_64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open PointArgs (sp)

variable {s t : Cpu} {auth right : Authority} {adx : Bool}


theorem Start.writes (h : Start r p base adx auth s) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s) auth) {u : Cpu} {events}
    (done : SerialResult (h.enter.2.1.invoke v site) u events)
    (away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch) :
    ∀ q, r.scratch.Contains q → ¬r.poly.Contains q → (Crypto.X86_64.byteView u.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  let c := h.enter.2.1.invoke v site
  have dest : outputArea c.cpu c.n = r.poly := by
    change outputArea (launch p base s) 4096 = _
    unfold outputArea
    rw [h.enter.2.1.output]
    rfl
  intro q hit out
  rw [← dest] at out
  have eq := done.output.frame q (fun bad => h.enter.2.1.away q ⟨bad,hit⟩) out
  have first := Crypto.BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (base + 279#64)
    h.linkValid q (fun bad => away q ⟨bad,hit⟩)
  refine Eq.trans ?_ first
  rw [← Crypto.X86_64.byteView_write64,← h.enter.2.2.2]
  exact congrArg (fun b => some (none,b)) eq

#print axioms Start.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse

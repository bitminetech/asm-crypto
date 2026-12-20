import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseSite

import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ParseResult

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


theorem Start.bytes (h : Start r p base s) (_v : r.Valid) :
    inputVector (n := 4096) (launch p base s).mem r.source.base =
    inputVector (n := 4096) s.mem r.source.base := by
  rw [h.enter.2.2.2]

theorem Start.answer (h : Start r p base s) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s)) {u : State} {events}
    (done : SerialResult (h.enter.2.1.invoke v site) u events) :
    u.pc = base + 268#64 ∧
    BlobRow.Parsed r (inputVector (n := 4096) s.mem r.source.base) u.mem (u.readReg64 .x0) := by
  let c := h.enter.2.1.invoke v site
  have eq : inputs c = fields (inputVector (n := 4096) s.mem r.source.base) := by
    unfold c
    rw [h.enter.2.1.inputs v site,h.bytes v]
    rfl
  have dest : outputArea c.cpu c.n = r.poly := by
    change outputArea (launch p base s) 4096 = _
    unfold outputArea
    rw [h.enter.2.1.output]
    rfl
  refine ⟨done.returned.trans h.enter.2.1.link,done.status.trans (congrArg BlobToPoly.status eq),?_⟩
  intro j hj
  have written : outputs c = writtenPrefix (fields (inputVector (n := 4096) s.mem r.source.base)) :=
    congrArg writtenPrefix eq
  rw [← written] at hj ⊢
  have filled := done.output.filled j hj
  rw [← dest]
  exact filled

theorem Start.pair (h : Start r p base s) (k : Start r p base t) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s)) (other : BlobVerifierSite (target base) (launch p base t))
    (stack : s.sp = t.sp)
    (data : inputVector (n := 4096) s.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ args body u w, args = log p base s ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) s args (launch p base s) ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) t args (launch p base t) ∧
      SerialResult (h.enter.2.1.invoke v site) u body ∧ SerialResult (k.enter.2.1.invoke v other) w body := by
  have spEq := h.enter.2.2.1.trans (stack.trans k.enter.2.2.1.symm)
  have same := (h.bytes v).trans (data.trans (k.bytes v).symm)
  obtain ⟨u,w,body,left,right⟩ := h.enter.2.1.pair k.enter.2.1 v site other spEq same
  have second := k.enter.1
  rw [← h.trace k stack] at second
  exact ⟨_,_,u,w,rfl,h.enter.1,second,left,right⟩

#print axioms Start.bytes
#print axioms Start.answer
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse

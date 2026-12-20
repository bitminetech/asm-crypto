import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseSite

import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ParseResult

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


theorem Start.bytes (h : Start r p base adx auth s) (v : r.Valid) :
    inputVector (n := 4096) (launch p base s).mem r.source.base =
    inputVector (n := 4096) s.mem r.source.base := by
  rw [h.enter.2.2.2]
  apply Vector.ext
  intro i hi
  simp only [inputVector,Vector.getElem_ofFn]
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset r.source v.slice.1 i hi
  have kept := Crypto.BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (base + 279#64)
    h.linkValid _ (fun q => h.linkAway _ ⟨q,v.slice.2 _ hit⟩)
  rw [← Crypto.X86_64.byteView_write64] at kept
  exact congrArg UInt8.ofBitVec (Prod.mk.inj (Option.some.inj kept)).2

theorem Start.answer (h : Start r p base adx auth s) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s) auth) {u : Cpu} {events}
    (done : SerialResult (h.enter.2.1.invoke v site) u events) :
    u.rip = base + 279#64 ∧
    BlobRow.Parsed r (inputVector (n := 4096) s.mem r.source.base) (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) := by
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

theorem Start.pair (h : Start r p base adx auth s) (k : Start r p base adx right t) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s) auth) (other : BlobVerifierSite (target base) (launch p base t) right)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (data : inputVector (n := 4096) s.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ args body u w, args = fullLog p s ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) auth s args (launch p base s) ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) right t args (launch p base t) ∧
      SerialResult (h.enter.2.1.invoke v site) u body ∧ SerialResult (k.enter.2.1.invoke v other) w body := by
  have spEq := h.enter.2.2.1.trans ((congrArg (· - 8#64) stack).trans k.enter.2.2.1.symm)
  have same := (h.bytes v).trans (data.trans (k.bytes v).symm)
  obtain ⟨u,w,body,left,right⟩ := h.enter.2.1.pair k.enter.2.1 v site other spEq same
  have second := k.enter.1
  rw [← h.trace k stack] at second
  exact ⟨_,_,u,w,rfl,h.enter.1,second,left,right⟩

#print axioms Start.bytes
#print axioms Start.answer
#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse

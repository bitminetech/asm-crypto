import Proofs.KzgVerifyBlobKzgProofBatch.X86PointSite

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Address} {p : Placement}
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)

structure Start (r : PointRow) (p : Placement) (base : Address) (adx : Bool)
    (auth : Authority) (s : Cpu) : Prop where
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset r.proof)
  image : loaded (Calls.bytes adx p) base s
  code : CodeAuthority (Calls.bytes adx p) base auth
  live : s.ms = none
  ready : Ready auth s (ops r.proof)
  can : canonical (Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch.target p (call r.proof) base) = true
  push : PermittedAccesses auth (execute (ops r.proof) s) (Calls.call p (call r.proof)) (Calls.callPush s)
  idx : index r.proof s = BitVec.ofNat 64 r.index
  input : src r.proof s = r.input.base
  array : dst r.proof s = r.array.base
  frame : Frame r (sp s - 8#64)

variable {s t : Cpu} {auth right : Authority} {adx : Bool}

theorem Start.enter (h : Start r p base adx auth s) :
    let u := launch r.proof p base s
    LinkedReplay (family (Calls.bytes adx p) base) auth s (fullLog r.proof p s) u ∧
    Entry r base u ∧ sp u = sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (sp s - 8#64) (link r base) := by
  obtain ⟨path,pos,stack,inp,out,mem,live⟩ :=
    run r.proof adx base s auth h.placed h.pc h.image h.code h.live h.ready h.can h.push
  rw [h.idx,h.input,r.source_base] at inp
  rw [h.idx,h.array,r.output_base] at out
  refine ⟨path,⟨pos,?_,inp,out,?_,live⟩,stack,mem⟩
  · change (launch r.proof p base s).mem.readSize .q (sp (launch r.proof p base s)) = _
    rw [mem,stack,Crypto.X86_64.read64_write64]
    rfl
  · change Frame r (sp (launch r.proof p base s))
    rw [stack]
    exact h.frame

theorem Start.trace (h : Start r p base adx auth s) (k : Start r p base adx right t)
    (stack : sp s = sp t) : fullLog r.proof p s = fullLog r.proof p t := by
  have pc := h.pc.trans k.pc.symm
  simp only [fullLog,log,Calls.callPush,pc,stack,show s.regs.get .rsp = t.regs.get .rsp from stack]

#print axioms Start.enter
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate

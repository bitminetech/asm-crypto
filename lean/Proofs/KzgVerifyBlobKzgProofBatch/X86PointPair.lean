import Proofs.KzgVerifyBlobKzgProofBatch.X86PointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.X86_64
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open PointArgs
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Crypto.Baseline.Address} {p : Placement}
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)

structure Segment (r : PointRow) (p : Placement) (base : Crypto.Baseline.Address) (adx : Bool)
    (auth : Authority) (s : Cpu) (args body : List Event) (u : Cpu) : Prop where
  events : args = fullLog r.proof p s
  bounded : body.length ≤ instructionBound adx
  prefixRun : LinkedReplay (PointArgs.family (Calls.bytes adx p) base) auth s args (launch r.proof p base s)
  callRun : LinkedReplay (KzgValidateG1.X86_64.family adx (target base))
    (authority adx (target base) (launch r.proof p base s) auth) (launch r.proof p base s) body u
  result : Result (launch r.proof p base s) u
  pc : u.rip = link r base
  stack : sp u = sp s

theorem Start.pair {s t : Cpu} {adx : Bool} {auth right : Authority} (v : r.Valid)
    (h : Start r p base adx auth s) (k : Start r p base adx right t) (stack : sp s = sp t)
    (one : PointSite adx (target base) (launch r.proof p base s) auth)
    (two : PointSite adx (target base) (launch r.proof p base t) right)
    (data : callerEncoded (launch r.proof p base s) = callerEncoded (launch r.proof p base t)) :
    ∃ args body u w, List.length body ≤ instructionBound adx ∧
      Segment r p base adx auth s args body u ∧ Segment r p base adx right t args body w := by
  obtain ⟨first,a,spA,_⟩ := h.enter
  obtain ⟨second,b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans ((congrArg (· - 8#64) stack).trans spB.symm)) data
  obtain ⟨body,u,w,lrun,rrun,bound,x,y⟩ :=
    paired_serial (a.resources v one) (b.resources v two) pub
  rw [← h.trace k stack] at second
  refine ⟨_,_,u,w,bound,⟨rfl,bound,first,lrun,x,x.abi.returnPC.trans a.link,?_⟩,
    ⟨h.trace k stack,bound,second,rrun,y,y.abi.returnPC.trans b.link,?_⟩⟩
  · unfold sp at spA spB ⊢
    rw [x.abi.stack,spA,BitVec.sub_add_cancel]
  · unfold sp at spA spB ⊢
    rw [y.abi.stack,spB,BitVec.sub_add_cancel]

#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate

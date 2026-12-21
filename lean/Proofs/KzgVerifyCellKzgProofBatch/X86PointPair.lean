import Proofs.KzgVerifyCellKzgProofBatch.X86PointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.X86_64
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Entrance.Blocks (Context)
open Entrance.Rows
variable {r : PointRow} {c : Context}
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)

structure Segment (r : PointRow) (c : Context) (s : Cpu) (args body : List Event) (u : Cpu) : Prop where
  count : args.length = (Entrance.Rows.args (row r)).length + 1
  bounded : body.length ≤ instructionBound c.adx
  prefixRun : Path c s args (launch r c s)
  callRun : LinkedReplay (KzgValidateG1.X86_64.family c.adx (target c.base))
    (authority c.adx (target c.base) (launch r c s) c.auth) (launch r c s) body u
  result : Result (launch r c s) u
  pc : u.rip = link r c.base
  stack : u.regs.get .rsp = s.regs.get .rsp

theorem Start.pair {s t : Cpu} (v : r.Valid)
    (h : Start r c s) (k : Start r c t) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (one : PointSite c.adx (target c.base) (launch r c s) c.auth)
    (two : PointSite c.adx (target c.base) (launch r c t) c.auth)
    (data : callerEncoded (launch r c s) = callerEncoded (launch r c t)) :
    ∃ args body u w, List.length body ≤ instructionBound c.adx ∧
      Segment r c s args body u ∧ Segment r c t args body w := by
  obtain ⟨log,first,second,len⟩ := h.body.paired k.body stack
  obtain ⟨a,spA,_⟩ := h.enter
  obtain ⟨b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans ((congrArg (· - 8#64) stack).trans spB.symm)) data
  obtain ⟨body,u,w,lrun,rrun,bound,x,y⟩ :=
    paired_serial (a.resources v one) (b.resources v two) pub
  refine ⟨_,_,u,w,bound,⟨len,bound,first,lrun,x,x.abi.returnPC.trans a.link,?_⟩,
    ⟨len,bound,second,rrun,y,y.abi.returnPC.trans b.link,?_⟩⟩
  · rw [x.abi.stack,spA,BitVec.sub_add_cancel]
  · rw [y.abi.stack,spB,BitVec.sub_add_cancel]

#print axioms Start.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate

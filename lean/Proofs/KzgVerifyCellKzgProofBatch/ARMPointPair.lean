import Proofs.KzgVerifyCellKzgProofBatch.ARMPointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.ARM64
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Entrance.Blocks (Context Path)
open Entrance.Rows
variable {r : PointRow} {c : Context}
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)

structure Segment (r : PointRow) (c : Context) (s : State)
    (args body : List InstructionObservation) (u : State) : Prop where
  count : args.length = (Entrance.Rows.args (row r)).length + 1
  bounded : body.length ≤ instructionBound
  prefixRun : Path c s args (launch r c s)
  callRun : LinkedExecution (imageAt (target c.base)) (launch r c s) body u
  result : SerialResult (launch r c s) u
  pc : u.pc = link r c.base
  sp : u.sp = s.sp

theorem Start.pair {s t : State} (v : r.Valid)
    (h : Start r c s) (k : Start r c t) (stack : s.sp = t.sp)
    (left : PointSite (target c.base) (launch r c s))
    (right : PointSite (target c.base) (launch r c t))
    (data : inputBytes (launch r c s) = inputBytes (launch r c t)) :
    ∃ args body u w, List.length body ≤ instructionBound ∧
      Segment r c s args body u ∧ Segment r c t args body w := by
  obtain ⟨log,first,second,len⟩ := h.body.paired k.body stack
  obtain ⟨a,spA,_⟩ := h.enter
  obtain ⟨b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans (stack.trans spB.symm)) data
  obtain ⟨u,w,body,one,two,bound,x,y⟩ :=
    paired_serial (a.resources v left) (b.resources v right) pub
  exact ⟨_,_,u,w,bound,⟨len,bound,first,one,x,x.returned.trans a.link,x.sp.trans spA⟩,
    ⟨len,bound,second,two,y,y.returned.trans b.link,y.sp.trans spB⟩⟩

#print axioms Start.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validate

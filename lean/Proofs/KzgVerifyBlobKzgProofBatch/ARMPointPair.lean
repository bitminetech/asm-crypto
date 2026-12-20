import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.ARM64
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open PointArgs
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Crypto.Baseline.Address} {p : Placement}
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)

structure Segment (r : PointRow) (p : Placement) (base : Crypto.Baseline.Address) (s : State)
    (args body : List InstructionObservation) (u : State) : Prop where
  events : args = log r.proof p base s
  bounded : body.length ≤ instructionBound
  prefixRun : LinkedExecution (fun _ : Unit => Calls.program p base) s args (launch r.proof p base s)
  callRun : LinkedExecution (imageAt (target base)) (launch r.proof p base s) body u
  result : SerialResult (launch r.proof p base s) u
  pc : u.pc = link r base
  sp : u.sp = s.sp

theorem Start.pair {s t : State} (v : r.Valid)
    (h : Start r p base s) (k : Start r p base t) (stack : s.sp = t.sp)
    (left : PointSite (target base) (launch r.proof p base s))
    (right : PointSite (target base) (launch r.proof p base t))
    (data : inputBytes (launch r.proof p base s) = inputBytes (launch r.proof p base t)) :
    ∃ args body u w, List.length body ≤ instructionBound ∧
      Segment r p base s args body u ∧ Segment r p base t args body w := by
  obtain ⟨first,a,spA,_⟩ := h.enter
  obtain ⟨second,b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans (stack.trans spB.symm)) data
  obtain ⟨u,w,body,one,two,bound,x,y⟩ :=
    paired_serial (a.resources v left) (b.resources v right) pub
  rw [← h.trace k stack] at second
  exact ⟨_,_,u,w,bound,⟨rfl,bound,first,one,x,x.returned.trans a.link,x.sp.trans spA⟩,
    ⟨h.trace k stack,bound,second,two,y,y.returned.trans b.link,y.sp.trans spB⟩⟩

#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate

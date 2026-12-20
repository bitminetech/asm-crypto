import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open PointArgs
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
variable {r : PointRow} {base : Crypto.Baseline.Address} {p : Placement}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

structure Segment (r : PointRow) (p : Placement) (base : Crypto.Baseline.Address) (s : CPU)
    (env : MemorySchedule (scopeAt (target base) (launch r.proof p base s)).protected)
    (m : Machine) (args : List (List Access)) (body : List Event) (f : Machine) (u : CPU) : Prop where
  events : args = log r.proof s
  bounded : body.length ≤ instructionBound
  prefixRun : Path p base s args (launch r.proof p base s)
  callRun : CheckedRun (target base) (launch r.proof p base s) env m body f u
  pc : u.pc = link r base
  stack : u.reg 2 = s.reg 2

theorem Start.pair {s t : CPU} {m n : Machine} (v : r.Valid)
    (h : Start r p base s) (k : Start r p base t) (stack : s.reg 2 = t.reg 2)
    (one : PointSite (target base) (launch r.proof p base s))
    (two : PointSite (target base) (launch r.proof p base t))
    (data : callerBytes (launch r.proof p base s) = callerBytes (launch r.proof p base t))
    (envS : MemorySchedule (scopeAt (target base) (launch r.proof p base s)).protected)
    (envT : MemorySchedule (scopeAt (target base) (launch r.proof p base t)).protected)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m (launch r.proof p base s))
    (stateT : StateAgrees n (launch r.proof p base t)) :
    ∃ args body f g u w, List.length body ≤ instructionBound ∧
      Segment r p base s envS m args body f u ∧ Segment r p base t envT n args body g w := by
  obtain ⟨first,a,spA,_⟩ := h.enter
  obtain ⟨second,b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans (stack.trans spB.symm)) data
  obtain ⟨body,f,g,u,w,bound,x,y⟩ :=
    retire_pair (envS := envS) (envT := envT) a.pc b.pc (a.resources v one) (b.resources v two)
      pub boardS boardT stateS stateT
  rw [← h.trace k] at second
  exact ⟨_,_,f,g,u,w,bound,⟨rfl,bound,first,x,x.value.pc.trans a.link,x.value.stack.trans spA⟩,
    ⟨h.trace k,bound,second,y,y.value.pc.trans b.link,y.value.stack.trans spB⟩⟩

#print axioms Start.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate

import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointEnter

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Region Authority)
open Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Entrance.Blocks (Context Path)
open Entrance.Rows
variable {r : PointRow} {c : Context}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

structure Segment (r : PointRow) (c : Context) (s : CPU)
    (env : MemorySchedule (scopeAt (target c.base) (launch r c s)).protected)
    (m : Machine) (args : List (List Access)) (body : List Event) (f : Machine) (u : CPU) : Prop where
  count : args.length = (Entrance.Rows.args (row r)).length + 1
  bounded : body.length ≤ instructionBound
  prefixRun : Path c s args (launch r c s)
  callRun : CheckedRun (target c.base) (launch r c s) env m body f u
  pc : u.pc = link r c.base
  stack : u.reg 2 = s.reg 2

theorem Start.pair {s t : CPU} {m n : Machine} (v : r.Valid)
    (h : Start r c s) (k : Start r c t) (stack : s.reg 2 = t.reg 2)
    (one : PointSite (target c.base) (launch r c s))
    (two : PointSite (target c.base) (launch r c t))
    (data : callerBytes (launch r c s) = callerBytes (launch r c t))
    (envS : MemorySchedule (scopeAt (target c.base) (launch r c s)).protected)
    (envT : MemorySchedule (scopeAt (target c.base) (launch r c t)).protected)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m (launch r c s))
    (stateT : StateAgrees n (launch r c t)) :
    ∃ args body f g u w, List.length body ≤ instructionBound ∧
      Segment r c s envS m args body f u ∧ Segment r c t envT n args body g w := by
  obtain ⟨log,first,second,len⟩ := h.body.paired k.body stack
  obtain ⟨a,spA,_⟩ := h.enter
  obtain ⟨b,spB,_⟩ := k.enter
  have pub := a.same b (spA.trans (stack.trans spB.symm)) data
  obtain ⟨body,f,g,u,w,bound,x,y⟩ :=
    retire_pair (envS := envS) (envT := envT) a.pc b.pc (a.resources v one) (b.resources v two)
      pub boardS boardT stateS stateT
  exact ⟨_,_,f,g,u,w,bound,⟨len,bound,first,x,x.value.pc.trans a.link,x.value.stack.trans spA⟩,
    ⟨len,bound,second,y,y.value.pc.trans b.link,y.value.stack.trans spB⟩⟩

#print axioms Start.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validate

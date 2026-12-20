import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidated

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : CPU} {ticks : Nat → Nat}

theorem AccessPlan.pair (p : AccessPlan parent ticks ctx l v entry)
    (q : AccessPlan parent ticks ctx l v s) (sameStack : entry.reg 2 = s.reg 2)
    (ptr : ctx.stack = (frame entry).child) (rom : Rom) (time : Nat) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e trace u z, ToRows parent ctx l v entry e trace u ∧ ToRows parent ctx l v s e trace z) := by
  rcases p.setup.pair q.setup sameStack with
    ⟨e,u,z,one,two⟩ | ⟨left,right,a,b,e,path,other⟩
  · exact .inl ⟨_,u,z,p.short one,q.short two⟩
  have ptr' : ctx.stack = (frame s).child := by
    rw [ptr]
    change entry.reg 2#5 = s.reg 2#5 at sameStack
    simp [Initialize.frame,sameStack]
  have one := p.validation left a ptr
  have two := q.validation right b ptr'
  obtain ⟨trace,u,z,k,r,t,_,_⟩ := one.pair two
  cases k with
  | some err =>
    exact .inl ⟨_,u,z,p.badRow left ptr path r,q.badRow right ptr' other t⟩
  | none =>
    exact .inr ⟨e,trace,u,z,p.validated left a ptr path r,q.validated right b ptr' other t⟩

theorem Stopped.answer {log} (h : Stopped parent ctx rom l v time entry log u) :
    Interior.Answer v l.valid u := by
  unfold Interior.Answer
  rw [h.result]
  exact ⟨rfl,by simp⟩

theorem Stopped.observed {log} (h : Stopped parent ctx rom l v time entry log u) :
    Journey.Observed parent ctx rom v (l.buffers v) l.settings l.valid time entry log.observations u ∧
    log.observations.length ≤ Journey.limit parent ctx (l.buffers v) v.blobs.size :=
  ⟨⟨log,h.run,rfl⟩,log.observationCount.le.trans h.bound⟩

#print axioms AccessPlan.pair
#print axioms Stopped.answer
#print axioms Stopped.observed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

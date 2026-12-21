import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecisionPlan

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

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)

structure DecisionPlan (parent : Crypto.Baseline.BorrowScope) (ticks : Nat → Nat) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : CPU) where
  challenge : TranscriptPlan parent ticks ctx l v time entry
  grants : ∀ {e log a u}, ToSeed parent ctx l v time entry e log a u →
    Decision.AccessPlan (records ctx parent) rom l v a u

structure ToReturn (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : CPU) (e : Records.Events)
    (log : Initial.Trace) (a : Batch) (u : CPU) (tr : Decision.Trace) (z : CPU) : Prop where
  seed : ToSeed parent ctx l v time entry e log a u
  run : Decision.Run (records ctx parent) rom v (l.scratch v) l.settings l.valid a u tr z
  stack : z.reg 2 = (frame entry).child + 48#64
  published : Caller.Published parent l v (frame entry) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) z.mem

variable {log : Initial.Trace} {tr : Decision.Trace}

theorem TranscriptPlan.inputs (p : TranscriptPlan parent ticks ctx l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Caller.Contents l v u.mem := by
  obtain ⟨m,kept,prior⟩ := d.pending
  have space := p.validation.setup.space
  exact prior.inputs space p.held (kept.inputs space (Initialize.saveInputs space p.validation.setup.inputs))

noncomputable def DecisionPlan.support (p : DecisionPlan parent ticks ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Decision.Support (records ctx parent) rom v (l.scratch v) l.settings l.valid a u :=
  (p.grants d).support (p.challenge.inputs d) d.current d.valid p.challenge.validation.setup.space
    p.challenge.held d.pc d.result

theorem DecisionPlan.finish (p : DecisionPlan parent ticks ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u)
    (h : Decision.Run (records ctx parent) rom v (l.scratch v) l.settings l.valid a u tr z) :
    ToReturn parent ctx rom l v time entry e log a u tr z := by
  have effect := h.published d.current d.valid p.challenge.validation.setup.space
    p.challenge.held
  obtain ⟨m,kept,prior⟩ := d.pending
  refine ⟨d,h,?_,kept.publish (prior.publish effect)⟩
  have stack : z.reg 2 = u.reg 2 + 48#64 := (h.result d.valid.ready).2.1
  rw [stack,d.current.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,Initialize.frame]

#print axioms TranscriptPlan.inputs
theorem DecisionPlan.pair (p : DecisionPlan parent ticks ctx rom l v time entry)
    (q : DecisionPlan parent ticks ctx rom l v time s) (sameStack : entry.reg 2 = s.reg 2)
    (ptr : ctx.stack = (frame entry).child) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u t tr z f, ToReturn parent ctx rom l v time entry e log a u tr z ∧
      ToReturn parent ctx rom l v time s e log a t tr f) := by
  rcases p.challenge.pair q.challenge sameStack ptr rom with
    stopped | ⟨e,log,a,u,t,left,right⟩
  · exact .inl stopped
  have stack : u.reg 2 = t.reg 2 := by
    rw [left.current.stack,right.current.stack]
    unfold Initialize.frame
    rw [sameStack]
  obtain ⟨tr,z,f,one,two⟩ := (p.support left).pair (q.support right) left.valid.ready stack
    left.result right.result
  exact .inr ⟨_,_,a,u,t,tr,z,f,p.finish left one,q.finish right two⟩

#print axioms DecisionPlan.support
#print axioms DecisionPlan.finish
#print axioms DecisionPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

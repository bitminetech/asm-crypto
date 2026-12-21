import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecisionPlan

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : State}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

structure DecisionPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : State) where
  challenge : TranscriptPlan parent ctx l v time entry
  grants : ∀ {e log a u}, ToSeed parent ctx l v time entry e log a u →
    Decision.AccessPlan (records ctx parent) rom l v a u

structure ToReturn (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : State) (e : Records.Events)
    (log : Initial.Trace) (a : Batch) (u : State) (tr : Decision.Trace) (z : State) : Prop where
  seed : ToSeed parent ctx l v time entry e log a u
  run : Decision.Run (records ctx parent) rom v (l.scratch v) l.settings l.valid a u tr z
  stack : z.sp = (frame entry).child
  live : z.status = .Running
  published : Caller.Published parent l v (frame entry) 96 (Crypto.HMACSHA256.ARM64.frameMem entry 96) z.mem

variable {log : Initial.Trace} {tr : Decision.Trace}

theorem TranscriptPlan.inputs (p : TranscriptPlan parent ctx l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Caller.Contents l v u.mem := by
  obtain ⟨m,kept,prior⟩ := d.pending
  have space := p.validation.setup.space
  exact prior.inputs space p.held (kept.inputs space (Initialize.saveInputs space p.validation.setup.inputs))

noncomputable def DecisionPlan.support (p : DecisionPlan parent ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Decision.Support (records ctx parent) rom v (l.scratch v) l.settings l.valid a u :=
  (p.grants d).support (p.challenge.inputs d) d.current d.valid p.challenge.validation.setup.space
    p.challenge.held d.pc d.live d.result

theorem DecisionPlan.finish (p : DecisionPlan parent ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u)
    (h : Decision.Run (records ctx parent) rom v (l.scratch v) l.settings l.valid a u tr z) :
    ToReturn parent ctx rom l v time entry e log a u tr z := by
  obtain ⟨effect,live⟩ := h.published d.current d.valid p.challenge.validation.setup.space
    p.challenge.held
  obtain ⟨m,kept,prior⟩ := d.pending
  refine ⟨d,h,?_,live,kept.publish (prior.publish effect)⟩
  have stack : z.sp = u.sp := (h.result d.valid.ready).2.1
  rw [stack,d.current.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,Initialize.frame]

#print axioms TranscriptPlan.inputs
theorem DecisionPlan.pair (p : DecisionPlan parent ctx rom l v time entry)
    (q : DecisionPlan parent ctx rom l v time s) (sameStack : entry.sp = s.sp) (sameLink : entry.readReg64 .lr = s.readReg64 .lr)
    (ptr : ctx.stack = (frame entry).child) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u t tr z f, ToReturn parent ctx rom l v time entry e log a u tr z ∧
      ToReturn parent ctx rom l v time s e log a t tr f) := by
  rcases p.challenge.pair q.challenge sameStack sameLink ptr rom with
    stopped | ⟨e,log,a,u,t,left,right⟩
  · exact .inl stopped
  have stack : u.sp = t.sp := by
    rw [left.current.stack,right.current.stack]
    simp [Initialize.frame,sameStack]
  obtain ⟨tr,z,f,one,two⟩ := (p.support left).pair (q.support right) left.valid.ready stack
    left.result right.result
  exact .inr ⟨_,_,a,u,t,tr,z,f,p.finish left one,q.finish right two⟩

#print axioms DecisionPlan.support
#print axioms DecisionPlan.finish
#print axioms DecisionPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation

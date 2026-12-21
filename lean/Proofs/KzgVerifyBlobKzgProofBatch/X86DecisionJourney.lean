import Proofs.KzgVerifyBlobKzgProofBatch.X86DecisionPlan

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}
open Initialize (Route Early)
open Initial (records)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {rom : Rom} {time : Nat} {e : Records.Events} {z : Cpu}

open Transcript (Constants work)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
structure DecisionPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu) where
  challenge : TranscriptPlan parent ctx l v time entry
  grants : ∀ {e log a u}, ToSeed parent ctx l v time entry e log a u →
    Decision.AccessPlan (records ctx parent) rom l v a u

structure ToReturn (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu) (e : Records.Events)
    (log : Initial.Trace) (a : Batch) (u : Cpu) (tr : Decision.Trace) (z : Cpu) : Prop where
  seed : ToSeed parent ctx l v time entry e log a u
  run : Decision.Run (records ctx parent) rom v (l.scratch v) l.settings l.valid a u tr z
  stack : z.regs.get .rsp = (frame entry).child + 8#64
  live : z.ms = none
  published : Caller.Published parent l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) (Crypto.X86_64.byteView z.mem)

variable {log : Initial.Trace} {tr : Decision.Trace}

omit [Crypto.BlsG2Double.X86_64.FeatureProfile] in
theorem TranscriptPlan.inputs (p : TranscriptPlan parent ctx l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Caller.Contents l v (Crypto.X86_64.byteView u.mem) := by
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
  have stack : z.regs.get .rsp = u.regs.get .rsp := (h.result d.valid.ready).2.1
  rw [stack,d.current.stack]
  unfold Crypto.BlsMillerLoop.Stack.child Initialize.frame;dsimp;bv_omega

#print axioms TranscriptPlan.inputs
theorem DecisionPlan.pair (p : DecisionPlan parent ctx rom l v time entry)
    (q : DecisionPlan parent ctx rom l v time s) (sameStack : entry.regs.get .rsp = s.regs.get .rsp)
    (ptr : ctx.stack = (frame entry).child) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u t tr z f, ToReturn parent ctx rom l v time entry e log a u tr z ∧
      ToReturn parent ctx rom l v time s e log a t tr f) := by
  rcases p.challenge.pair q.challenge sameStack ptr rom with
    stopped | ⟨e,log,a,u,t,left,right⟩
  · exact .inl stopped
  have stack : u.regs.get .rsp = t.regs.get .rsp := by
    rw [left.current.stack,right.current.stack]
    simp [Initialize.frame,sameStack]
  obtain ⟨tr,z,f,one,two⟩ := (p.support left).pair (q.support right) left.valid.ready stack
    left.result right.result
  exact .inr ⟨_,_,a,u,t,tr,z,f,p.finish left one,q.finish right two⟩

#print axioms DecisionPlan.support
#print axioms DecisionPlan.finish
#print axioms DecisionPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

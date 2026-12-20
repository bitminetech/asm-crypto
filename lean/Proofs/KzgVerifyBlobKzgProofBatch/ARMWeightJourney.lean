import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailLaunch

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

structure WeightPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : State) where
  challenge : TranscriptPlan parent ctx l v time entry
  grants : ∀ {e log a u}, ToSeed parent ctx l v time entry e log a u →
    Weighting.AccessPlan (records ctx parent) rom l v a u

structure ToDifferences (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : State) (e : Records.Events)
    (log : Initial.Trace) (a : Batch) (u : State) (tr : Weighting.Trace) (z : State) : Prop where
  seed : ToSeed parent ctx l v time entry e log a u
  run : Weighting.Run (records ctx parent) rom v (l.scratch v) a u tr z
  values : Weights.Weighted v (l.scratch v) z.mem a
  position : Tail.Position (records ctx parent) l v entry 0 z
  pending : ∃ m, Caller.Unpublished l v (frame entry) 96 (Crypto.HMACSHA256.ARM64.frameMem entry 96) m ∧
    Caller.Progress parent l v (frame entry) 72 96 m z.mem

variable {log : Initial.Trace} {tr : Weighting.Trace}

def WeightPlan.support (p : WeightPlan parent ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u) :
    Weighting.Support (records ctx parent) rom v (l.scratch v) a u :=
  (p.grants d).support d.current d.valid p.challenge.validation.setup.space p.challenge.held
    d.pc d.live d.result

theorem WeightPlan.finish (p : WeightPlan parent ctx rom l v time entry)
    (d : ToSeed parent ctx l v time entry e log a u)
    (h : Weighting.Run (records ctx parent) rom v (l.scratch v) a u tr z) :
    ToDifferences parent ctx rom l v time entry e log a u tr z := by
  obtain ⟨pos,movement⟩ := Tail.start h d.current d.valid p.challenge.validation.setup.space
    p.challenge.held
  obtain ⟨m,kept,prior⟩ := d.pending
  exact ⟨d,h,(h.result d.valid.ready).1,pos,m,kept,prior.trans movement⟩

theorem WeightPlan.pair (p : WeightPlan parent ctx rom l v time entry)
    (q : WeightPlan parent ctx rom l v time s) (sameStack : entry.sp = s.sp) (sameLink : entry.readReg64 .lr = s.readReg64 .lr)
    (ptr : ctx.stack = (frame entry).child) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u t tr z f, ToDifferences parent ctx rom l v time entry e log a u tr z ∧
      ToDifferences parent ctx rom l v time s e log a t tr f) := by
  rcases p.challenge.pair q.challenge sameStack sameLink ptr rom with
    stopped | ⟨e,log,a,u,t,left,right⟩
  · exact .inl stopped
  have stack : u.sp = t.sp := by
    rw [left.current.stack,right.current.stack]
    simp [Initialize.frame,sameStack]
  obtain ⟨tr,z,f,one,two⟩ := (p.support left).pair (q.support right) left.valid.ready stack
    left.result right.result
  exact .inr ⟨_,_,a,u,t,tr,z,f,p.finish left one,q.finish right two⟩

#print axioms WeightPlan.support
#print axioms WeightPlan.finish
#print axioms WeightPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation

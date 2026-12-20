import Proofs.KzgVerifyBlobKzgProofBatch.X86TailLaunch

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

structure WeightPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu) where
  challenge : TranscriptPlan parent ctx l v time entry
  grants : ∀ {e log a u}, ToSeed parent ctx l v time entry e log a u →
    Weighting.AccessPlan (records ctx parent) rom l v a u

structure ToDifferences (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (rom : Rom)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu) (e : Records.Events)
    (log : Initial.Trace) (a : Batch) (u : Cpu) (tr : Weighting.Trace) (z : Cpu) : Prop where
  seed : ToSeed parent ctx l v time entry e log a u
  run : Weighting.Run (records ctx parent) rom v (l.scratch v) a u tr z
  values : Weights.Weighted v (l.scratch v) (Crypto.X86_64.byteView z.mem) a
  position : Tail.Position (records ctx parent) l v entry 0 z
  pending : ∃ m, Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) m ∧
    Caller.Progress parent l v (frame entry) 80 48 m (Crypto.X86_64.byteView z.mem)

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

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

theorem WeightPlan.pair (p : WeightPlan parent ctx rom l v time entry)
    (q : WeightPlan parent ctx rom l v time s) (sameStack : entry.regs.get .rsp = s.regs.get .rsp)
    (ptr : ctx.stack = (frame entry).child) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u t tr z f, ToDifferences parent ctx rom l v time entry e log a u tr z ∧
      ToDifferences parent ctx rom l v time s e log a t tr f) := by
  rcases p.challenge.pair q.challenge sameStack ptr rom with
    stopped | ⟨e,log,a,u,t,left,right⟩
  · exact .inl stopped
  have stack : u.regs.get .rsp = t.regs.get .rsp := by
    rw [left.current.stack,right.current.stack]
    simp [Initialize.frame,sameStack]
  obtain ⟨tr,z,f,one,two⟩ := (p.support left).pair (q.support right) left.valid.ready stack
    left.result right.result
  exact .inr ⟨_,_,a,u,t,tr,z,f,p.finish left one,q.finish right two⟩

#print axioms WeightPlan.support
#print axioms WeightPlan.finish
#print axioms WeightPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

import Proofs.KzgVerifyBlobKzgProofBatch.X86DigestPlan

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

structure TranscriptPlan (parent : Crypto.Baseline.BorrowScope) (ctx : Context)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : Cpu) where
  validation : AccessPlan parent ctx l v entry
  held : Caller.Borrow parent l v (frame entry)
  head : ∀ {e trace u}, ToRows parent ctx l v entry e trace u → HeaderAccess ctx l v u
  random : ∀ {e trace u a}, ToRows parent ctx l v entry e trace u →
    Rows v (l.scratch v) (Crypto.X86_64.byteView u.mem) v.blobs.size a →
    Records.RandomPlan (records ctx parent) l v a (time + e.length + trace.steps) u

structure ToSeed (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (l : Caller.Layout)
    (v : Input) (time : Nat) (entry : Cpu) (e : Records.Events) (log : Initial.Trace)
    (a : Batch) (z : Cpu) : Prop where
  route : Route (records ctx parent) v entry e
  run : Initial.Run parent ctx v (l.buffers v) (time + e.length) (Initialize.first entry) log z none
  valid : (l.buffers v).Valid v
  result : Transcript.Randomized v (l.scratch v) (Crypto.X86_64.byteView z.mem) a
  ref : reference v = (0,some (verdict v.setup a))
  pc : z.rip = ctx.base + 704#64
  live : z.ms = none
  current : Records.Current l v entry z
  pending : ∃ m, Caller.Unpublished l v (frame entry) 48 (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory entry 6)) m ∧
    Caller.Progress parent l v (frame entry) 80 48 m (Crypto.X86_64.byteView z.mem)

theorem ToRows.current (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child) :
    Records.Current l v entry u := ⟨d.body ptr,d.table,d.inputs⟩

variable {challenge : RandomStage.Trace}

def TranscriptPlan.support (p : TranscriptPlan parent ctx l v time entry)
    (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (data : Rows v (l.scratch v) (Crypto.X86_64.byteView u.mem) v.blobs.size a) :
    RandomStage.Support (records ctx parent) (l.buffers v) v a (time + e.length + trace.steps) u :=
  (p.random d data).support (d.current ptr) (d.start ptr p.validation.setup (p.head d))
    p.validation.setup.space p.held

theorem TranscriptPlan.finish (p : TranscriptPlan parent ctx l v time entry)
    (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (data : Rows v (l.scratch v) (Crypto.X86_64.byteView u.mem) v.blobs.size a)
    (ref : reference v = (0,some (verdict v.setup a)))
    (ran : RandomStage.Run (records ctx parent) (l.buffers v) v a (time + e.length + trace.steps) u challenge z) :
    ToSeed parent ctx l v time entry e (.accepted trace challenge) a z := by
  have space := p.validation.setup.space
  have keep := Records.randomMovement ran (d.current ptr)
    (d.start ptr p.validation.setup (p.head d)) d.launch.valid space p.held
  have movement := keep.1
  exact ⟨d.route,.accepted d.run data ref ran,d.launch.valid,ran.result.2.2,ref,ran.result.1,
    keep.2,(d.current ptr).advance movement space p.held,_,d.held,movement.progress⟩

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

theorem TranscriptPlan.pair (p : TranscriptPlan parent ctx l v time entry)
    (q : TranscriptPlan parent ctx l v time s) (sameStack : entry.regs.get .rsp = s.regs.get .rsp)
    (ptr : ctx.stack = (frame entry).child) (rom : Rom) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u z, ToSeed parent ctx l v time entry e log a u ∧ ToSeed parent ctx l v time s e log a z) := by
  rcases p.validation.pair q.validation sameStack ptr rom time with
    stopped | ⟨e,trace,u,z,left,right⟩
  · exact .inl stopped
  have ptr' : ctx.stack = (frame s).child := by
    rw [ptr]
    simp [Initialize.frame,sameStack]
  obtain ⟨a,rows,_,ref⟩ := left.batch
  obtain ⟨b,other,_,_⟩ := right.batch
  have eq : a = b := by
    have same := rows.done.symm.trans other.done
    cases same
    rfl
  subst b
  obtain ⟨log,t,f,first,second⟩ := (p.support left ptr rows).pair (q.support right ptr' other)
    (left.stack.trans right.stack.symm) p.validation.setup.space.valid.extent rows other
  exact .inr ⟨_,_,a,t,f,p.finish left ptr rows ref first,q.finish right ptr' other ref second⟩

#print axioms ToRows.current
#print axioms TranscriptPlan.support
#print axioms TranscriptPlan.finish
#print axioms TranscriptPlan.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

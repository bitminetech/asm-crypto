import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestPlan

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

structure TranscriptPlan (parent : Crypto.Baseline.BorrowScope) (ticks : Nat → Nat) (ctx : Context)
    (l : Caller.Layout) (v : Input) (time : Nat) (entry : CPU) where
  validation : AccessPlan parent ticks ctx l v entry
  held : Caller.Borrow parent l v (frame entry)
  head : ∀ {e trace u}, ToRows parent ctx l v entry e trace u → HeaderAccess ctx l v u
  random : ∀ {e trace u a}, ToRows parent ctx l v entry e trace u →
    Rows v (l.scratch v) u.mem v.blobs.size a →
    Records.RandomPlan (records ctx parent) l v a (time + e.length + trace.steps) u

structure ToSeed (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (l : Caller.Layout)
    (v : Input) (time : Nat) (entry : CPU) (e : Records.Events) (log : Initial.Trace)
    (a : Batch) (z : CPU) : Prop where
  route : Route (records ctx parent) v entry e
  run : Initial.Run parent ctx v (l.buffers v) (time + e.length) (Initialize.first entry) log z none
  valid : (l.buffers v).Valid v
  result : Transcript.Randomized v (l.scratch v) z.mem a
  ref : reference v = (0,some (verdict v.setup a))
  pc : z.pc = ctx.base + 600#64
  current : Records.Current l v entry z
  pending : ∃ m, Caller.Unpublished l v (frame entry) 112 (Crypto.Kzg.BatchImages.RISCV64.stackMemory entry) m ∧
    Caller.Progress parent l v (frame entry) 40 112 m z.mem

theorem ToRows.current (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child) :
    Records.Current l v entry u := ⟨d.body ptr,d.table,d.inputs⟩

variable {challenge : RandomStage.Trace}

noncomputable def TranscriptPlan.support (p : TranscriptPlan parent ticks ctx l v time entry)
    (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (data : Rows v (l.scratch v) u.mem v.blobs.size a) :
    RandomStage.Support (records ctx parent) (l.buffers v) v a (time + e.length + trace.steps) u :=
  (p.random d data).support (d.current ptr) (d.start ptr p.validation.setup (p.head d))
    p.validation.setup.space p.held

theorem TranscriptPlan.finish (p : TranscriptPlan parent ticks ctx l v time entry)
    (d : ToRows parent ctx l v entry e trace u) (ptr : ctx.stack = (frame entry).child)
    (data : Rows v (l.scratch v) u.mem v.blobs.size a)
    (ref : reference v = (0,some (verdict v.setup a)))
    (ran : RandomStage.Run (records ctx parent) (l.buffers v) v a (time + e.length + trace.steps) u challenge z) :
    ToSeed parent ctx l v time entry e (.accepted trace challenge) a z := by
  have space := p.validation.setup.space
  have keep := Records.randomMovement ran (d.current ptr)
    (d.start ptr p.validation.setup (p.head d)) d.launch.valid space p.held
  have movement := keep
  exact ⟨d.route,.accepted d.run data ref ran,d.launch.valid,ran.result.2.2,ref,ran.result.1,
    (d.current ptr).advance movement space p.held,_,d.held,movement.progress⟩

theorem TranscriptPlan.pair (p : TranscriptPlan parent ticks ctx l v time entry)
    (q : TranscriptPlan parent ticks ctx l v time s) (sameStack : entry.reg 2 = s.reg 2)
    (ptr : ctx.stack = (frame entry).child) (rom : Rom) :
    (∃ log u z, Stopped parent ctx rom l v time entry log u ∧ Stopped parent ctx rom l v time s log z) ∨
    (∃ e log a u z, ToSeed parent ctx l v time entry e log a u ∧ ToSeed parent ctx l v time s e log a z) := by
  rcases p.validation.pair q.validation sameStack ptr rom time with
    stopped | ⟨e,trace,u,z,left,right⟩
  · exact .inl stopped
  have ptr' : ctx.stack = (frame s).child := by
    rw [ptr]
    change entry.reg 2#5 = s.reg 2#5 at sameStack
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerValidation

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

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)

structure Source (ctx : Context) (l : Caller.Layout) (v : Input) (entry : CPU) (i : Nat) (s : CPU) : Prop where
  valid : (l.buffers v).Valid v
  lt : i < v.blobs.size
  space : Caller.Space l v (frame entry)
  ptr : ctx.stack = (frame entry).child
  stack : s.reg 2 = (frame entry).child
  inputs : Caller.Contents l v s.mem

theorem Reached.source (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child)
    (guard : Guard .validate ctx.profile ctx.base i v.blobs.size s)
    (lt : i < v.blobs.size) : Source ctx l v entry i (testState s) := by
  have stack := past.stack (first_stack start ptr)
  refine ⟨start.valid,lt,h.space,ptr,?_,?_⟩
  · unfold testState
    exact guard.state.2.1.trans (stack.trans ptr)
  · unfold testState
    rw [guard.state.2.2.1]
    exact past.contents h start ptr

theorem Source.parse (d : Source ctx l v entry i s) {first point}
    (run : Validate.Stage (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false) ctx.profile ctx.base s first point u)
    (gate : Gate .commitment ctx.profile ctx.base u) (zero : u.reg 10 = 0) :
    inputVector (n := 4096) (next .commitment ctx.base u).mem ((l.buffers v).layout v i).row.source.base = v.blobs[i]'d.lt := by
  have writes := run.effect d.space (d.valid.point d.lt false) rfl
    (by decide : 2880 ≤ 3904) d.stack
  rw [(gate.run zero).2.2]
  exact ((writes.inputs d.space d.inputs).row d.valid d.lt).1.blob

theorem Source.parsed (d : Source ctx l v entry i s) {first point args body}
    (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base (next .commitment ctx.base u) args body t) :
    Caller.Contents l v t.mem :=
  (afterParse (l := ((l.buffers v).layout v i)) pointRun parser d.space rfl (d.valid.point d.lt false)
    d.stack).inputs d.space d.inputs

theorem Source.hash (d : Source ctx l v entry i s) {first point args body}
    (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base (next .commitment ctx.base u) args body t)
    (gate : Gate .parse ctx.profile ctx.base t) (zero : t.reg 10 = 0) :
    Data ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) (next .parse ctx.base t).mem := by
  rw [(gate.run zero).2.2]
  exact ((d.parsed pointRun parser).row d.valid d.lt).1

theorem Source.proof (d : Source ctx l v entry i s) {first point args body hashed es evaluated log machine}
    (prep : Calculate.Prepared ctx.image ((l.buffers v).layout v i) ctx.profile ctx.base ctx.stack
      (v.blobs[i]'d.lt) (d.valid.key d.lt) machine s u t hashed first point args body es)
    (run : Evaluate.RISCV64.BlobRun prep.eval.invoke.invoke evaluated log) :
    (((l.buffers v).layout v i).row.point (l.buffers v).proofs true).read evaluated.mem = d.valid.proof d.lt := by
  have one := d.parsed prep.before.commitment prep.before.parse
  have two := prep.effect run d.space rfl (by decide : 592 ≤ 3904) (by decide : 800 ≤ 3904) d.ptr
  rw [(prep.before.gate.run prep.before.zero).2.2] at two
  exact ((two.inputs d.space one).row d.valid d.lt).2.2

#print axioms Reached.source
#print axioms Source.parse
#print axioms Source.parsed
#print axioms Source.hash
#print axioms Source.proof
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

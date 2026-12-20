import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerValidation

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

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)

structure Source (ctx : Context) (l : Caller.Layout) (v : Input) (entry : Cpu) (i : Nat) (s : Cpu) : Prop where
  valid : (l.buffers v).Valid v
  lt : i < v.blobs.size
  space : Caller.Space l v (frame entry)
  ptr : ctx.stack = (frame entry).child
  stack : s.regs.get .rsp - 8#64 = (frame entry).child
  inputs : Caller.Contents l v (Crypto.X86_64.byteView s.mem)

theorem Reached.source (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup env l v entry) (start : Launch env l v entry)
    (ptr : ctx.stack = (frame entry).child)
    (guard : Guard .validate ctx.profile ctx.base i v.blobs.size ctx.adx ctx.auth s)
    (lt : i < v.blobs.size) : Source ctx l v entry i (testState s) := by
  have stack := past.stack (first_stack start ptr)
  refine ⟨start.valid,lt,h.space,ptr,?_,?_⟩
  · unfold testState
    rw [guard.state.2.1,stack,BitVec.add_sub_cancel,ptr]
  · unfold testState
    rw [guard.state.2.2.1]
    exact past.contents h start ptr

theorem Source.parse (d : Source ctx l v entry i s) {first point}
    (run : Validate.Stage (((l.buffers v).layout v i).row.point ((l.buffers v).layout v i).commitments false) ctx.profile ctx.base ctx.adx ctx.auth s first point u)
    (gate : Gate .commitment ctx.profile ctx.base ctx.adx ctx.auth u) (zero : u.regs.get .rax = 0) :
    inputVector (n := 4096) (next .commitment ctx.base u).mem ((l.buffers v).layout v i).row.source.base = v.blobs[i]'d.lt := by
  have writes := run.effect d.space (d.valid.point d.lt false) rfl
    (by decide : 2568 ≤ 3688) d.stack rfl
  rw [(gate.run zero).2.2]
  exact ((writes.inputs d.space d.inputs).row d.valid d.lt).1.blob

theorem Source.parsed (d : Source ctx l v entry i s) {first point args body}
    (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t) :
    Caller.Contents l v (Crypto.X86_64.byteView t.mem) :=
  (afterParse (l := ((l.buffers v).layout v i)) pointRun parser d.space rfl (d.valid.point d.lt false)
    d.stack).inputs d.space d.inputs

theorem Source.hash (d : Source ctx l v entry i s) {first point args body}
    (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t)
    (gate : Gate .parse ctx.profile ctx.base ctx.adx ctx.auth t) (zero : t.regs.get .rax = 0) :
    Data ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) (Crypto.X86_64.byteView (next .parse ctx.base t).mem) := by
  rw [(gate.run zero).2.2]
  exact ((d.parsed pointRun parser).row d.valid d.lt).1

theorem Source.proof (d : Source ctx l v entry i s) {first point args body hashed es evaluated log hashAuth evalAuth}
    (prep : Calculate.Prepared ctx.image ((l.buffers v).layout v i) ctx.profile ctx.base ctx.stack
      (v.blobs[i]'d.lt) (d.valid.key d.lt) ctx.adx ctx.auth hashAuth evalAuth s u t hashed first point args body es)
    (run : Evaluate.X86_64.BlobRun prep.eval.invoke.invoke evaluated log) :
    (((l.buffers v).layout v i).row.point (l.buffers v).proofs true).read (Crypto.X86_64.byteView evaluated.mem) = d.valid.proof d.lt := by
  have one := d.parsed prep.before.commitment prep.before.parse
  have two := prep.effect run d.space rfl (by decide : 568 ≤ 3688) (by decide : 520 ≤ 3688) d.ptr rfl
  rw [(prep.before.gate.run prep.before.zero).2.2] at two
  exact ((two.inputs d.space one).row d.valid d.lt).2.2

#print axioms Reached.source
#print axioms Source.parse
#print axioms Source.parsed
#print axioms Source.hash
#print axioms Source.proof
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

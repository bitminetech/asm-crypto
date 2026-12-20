import Proofs.KzgVerifyBlobKzgProofBatch.X86ActiveRow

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

theorem Active.point (d : Active ctx l v entry i s) (proof : Bool) {args body}
    (run : Validate.Stage (((l.buffers v).layout v i).row.point
      (if proof then (l.buffers v).proofs else (l.buffers v).commitments) proof)
      ctx.profile ctx.base ctx.adx ctx.auth s args body t) :
    Active ctx l v entry i t :=
  d.advance run.preserves (pointStack run)
    (run.effect d.space (d.valid.point d.lt proof) rfl (by decide : 2568 ≤ 3688) d.stack rfl)

theorem Active.parser (d : Active ctx l v entry i s) {args body}
    (run : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth s args body t) :
    Active ctx l v entry i t :=
  d.advance run.preserves (parseStack run)
    (run.effect d.space rfl (by decide : 200 ≤ 3688) d.stack rfl)

theorem Active.parsed (d : Active ctx l v entry i s) {first point args body}
    (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t) : Active ctx l v entry i t :=
  ((d.point false pointRun.point).gate .commitment).parser parser

theorem Active.hashInput (d : Active ctx l v entry i s)
    (start : Calculate.Start false ((l.buffers v).layout v i) ctx.profile ctx.base ctx.adx ctx.auth s) :
    Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Data ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt)
      (Crypto.X86_64.byteView (Calculate.launch false ctx.profile ctx.base s).mem) := by
  have writes := start.effect d.space rfl d.stack rfl
  exact ((writes.inputs d.space d.inputs).row d.valid d.lt).1

theorem Active.hashed (d : Active ctx l v entry i s) {child} {es}
    (h : Calculate.HashStart ctx.image ((l.buffers v).layout v i) ctx.profile ctx.base ctx.stack
      (v.blobs[i]'d.lt) (d.valid.key d.lt) ctx.adx ctx.auth child s)
    (run : Challenge.X86_64.BlobRun h.invoke.invoke t es) :
    Active ctx l v entry i t := by
  have one := h.start.effect d.space rfl d.stack rfl
  have two := h.invoke.effect run d.space rfl (by decide : 568 ≤ 3688) d.ptr
  have regs := (Calculate.preserves false ctx.profile ctx.base s h.start.live).trans
    (Preserves.saved run.result.saved)
  apply d.advance regs _ (one.trans two)
  have pos := run.result.stack.trans (congrArg (· + 8#64) h.invoke.args.stack)
  exact pos.trans (by rw [← h.stack]; exact BitVec.sub_add_cancel _ _)

theorem Active.evaluated (d : Active ctx l v entry i s) {first point args body hashed es evaluated log hashAuth evalAuth}
    (prep : Calculate.Prepared ctx.image ((l.buffers v).layout v i) ctx.profile ctx.base ctx.stack
      (v.blobs[i]'d.lt) (d.valid.key d.lt) ctx.adx ctx.auth hashAuth evalAuth s u t hashed first point args body es)
    (run : Evaluate.X86_64.BlobRun prep.eval.invoke.invoke evaluated log) :
    Active ctx l v entry i evaluated := by
  have one := afterParse (l := ((l.buffers v).layout v i)) prep.before.commitment prep.before.parse
    d.space rfl (d.valid.point d.lt false) d.stack
  have two := prep.effect run d.space rfl (by decide : 568 ≤ 3688) (by decide : 520 ≤ 3688) d.ptr rfl
  rw [(prep.before.gate.run prep.before.zero).2.2] at two
  apply d.advance (prep.preserves run) _ (one.trans two)
  have eq := (prep.returnStack run d.ptr).trans d.stack.symm
  bv_omega

#print axioms Active.point
#print axioms Active.parser
#print axioms Active.parsed
#print axioms Active.hashInput
#print axioms Active.hashed
#print axioms Active.evaluated
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

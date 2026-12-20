import Proofs.KzgVerifyBlobKzgProofBatch.X86ChallengeAccess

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

open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)

structure EvalAccess (ctx : Context) (hashed : Cpu) extends Installed ctx hashed where
  args : CalcAccess ctx true hashed
  evaluation : Authority
  site : Evaluate.X86_64.BlobEvalSite (Dispatch.target ctx.profile (Calculate.call true) ctx.base) (Calculate.launch true ctx.profile ctx.base hashed) ctx.adx evaluation

def Active.evaluator (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    (align : (entry.regs.get .rsp).toNat % 16 = 8)
    {u t hashed : Cpu} {first point args body es}
    (front : Calculate.PrefixRun ((l.buffers v).layout v i) ctx.profile ctx.base
      (v.blobs[i]'d.lt) (d.valid.key d.lt) ctx.adx ctx.auth s u t first point args body)
    (h : Hashing ctx ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) t)
    (run : Challenge.X86_64.BlobRun h.ready.invoke.invoke hashed es)
    (g : EvalAccess ctx hashed) : Evaluator ctx ((l.buffers v).layout v i) hashed := by
  have before := (d.parsed front.commitment front.parse).gate .parse
  have now := before.hashed h.ready run
  have start := now.prepare (eval := true) g.toInstalled (h.ready.output run).1 run.result.live g.args
  have child : (Calculate.launch true ctx.profile ctx.base hashed).regs.get .rsp = (frame entry).child :=
    start.evaluate.2.2.1.trans now.stack
  have facts := setup.evalFrame align child
  exact ⟨g.evaluation,start,now.stackEq,by rw [d.ptr]; exact facts.1,facts.2.1,facts.2.2,g.site⟩

#print axioms Active.evaluator
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation

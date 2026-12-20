import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeAccess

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

open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.RISCV64 (Access)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.KzgValidateG1.RISCV64 (scopeAt)
variable {tick : Nat}

structure EvalAccess (parent : Crypto.Baseline.BorrowScope) (ctx : Context) (hashed : CPU) extends Installed ctx hashed where
  args : CalcAccess ctx true hashed
  machine : Machine
  site : Evaluate.RISCV64.BlobEvalSite (Dispatch.target ctx.profile (Calculate.call true) ctx.base) (Calculate.launch true ctx.profile ctx.base hashed) machine
  ambient : Ambient parent
  actual : CPU
  before : Machine
  inside : Included (Evaluate.RISCV64.sc (Calculate.launch true ctx.profile ctx.base hashed)) parent
  live : Live parent before (Calculate.launch true ctx.profile ctx.base hashed) actual

def Active.evaluator (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    (align : (entry.reg 2).toNat % 16 = 0)
    {u t hashed : CPU} {first point args body es}
    (front : Calculate.PrefixRun ((l.buffers v).layout v i) ctx.profile ctx.base
      (v.blobs[i]'d.lt) (d.valid.key d.lt) s u t first point args body)
    (h : Hashing ctx ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) t)
    (run : Challenge.RISCV64.BlobRun h.ready.invoke.invoke hashed es)
    (g : EvalAccess parent ctx hashed) : Evaluator parent tick ctx ((l.buffers v).layout v i) hashed := by
  have before := (d.parsed front.commitment front.parse).gate .parse
  have now := before.hashed h.ready run
  have start := now.prepare (eval := true) g.toInstalled (h.ready.output run).1 g.args
  have child : (Calculate.launch true ctx.profile ctx.base hashed).reg 2 = (frame entry).child :=
    start.evaluate.2.2.2.2.1.trans now.stack
  have facts := setup.evalFrame align child
  exact ⟨g.machine,start,now.stackEq,by rw [d.ptr]; exact facts.1,facts.2.1,facts.2.2,g.site,
    g.ambient,g.actual,g.before,g.inside,g.live⟩

#print axioms Active.evaluator
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

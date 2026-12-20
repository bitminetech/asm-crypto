import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : State}
open Crypto.ARM64.Imported (BorrowEnvironment)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}


theorem randomFixed (ctx : Context) (y : Bool) (s : State) :
    Fixed s (RandomArgs.launch y ctx.profile ctx.base s) := by
  cases y <;> constructor <;> rfl

theorem hashFixed {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t) :
    Fixed s t := by
  apply (randomFixed ctx false s).trans
  exact (Preserves.stable done.hash.returns.saved).baseRegs

theorem hashCursor {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t) :
    t.readReg64 .x28 = s.readReg64 .x28 := by
  refine Eq.trans (congrFun done.hash.returns.saved 10) ?_
  rfl

theorem reductionFixed {base : Address} {g : Reduction.Grant base s}
    (ran : Reduction.Run g body t) : Fixed s t ∧ t.status = .Running := by
  have result := Crypto.Kzg.Challenge.ARM64.Digest.result_control ran
  exact ⟨(Preserves.stable result.2.2.nonvolatile).baseRegs,result.2.1⟩

theorem reducedFixed {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t) :
    Fixed s t ∧ t.status = .Running := by
  have front := randomFixed ctx true s
  have back := reductionFixed done.run
  exact ⟨front.trans back.1,back.2⟩

#print axioms randomFixed
#print axioms hashFixed
#print axioms hashCursor
#print axioms reductionFixed
#print axioms reducedFixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records

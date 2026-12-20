import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowPrefix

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


open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.BlobToPoly.RISCV64 (BlobVerifierSite inputVector)
open Calculate (HashStart EvalStart Prepared PrefixRun prepareLog)


open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
variable {parent : Crypto.Baseline.BorrowScope} {tick : Nat}

structure Evaluator (parent : Crypto.Baseline.BorrowScope) (tick : Nat) (ctx : Context) (l : Layout) (hashed : CPU) where
  machine : Machine
  start : Calculate.Start true l ctx.profile ctx.base hashed
  stack : hashed.reg 2#5 = ctx.stack
  room : 800 ≤ ctx.stack.toNat
  aligned : (Evaluate.RISCV64.layoutAt (Calculate.launch true ctx.profile ctx.base hashed)).low.toNat % 16 = 0
  away : (Evaluate.RISCV64.layoutAt (Calculate.launch true ctx.profile ctx.base hashed)).area.Disjoint l.row.scratch
  site : Evaluate.RISCV64.BlobEvalSite (Dispatch.target ctx.profile (Calculate.call true) ctx.base) (Calculate.launch true ctx.profile ctx.base hashed) machine
  ambient : Ambient parent
  actual : CPU
  before : Machine
  inside : Included (Evaluate.RISCV64.sc (Calculate.launch true ctx.profile ctx.base hashed)) parent
  live : Live parent before (Calculate.launch true ctx.profile ctx.base hashed) actual

variable {ctx : Context} {l : Layout} {b : Blob} {c : Bytes48}
    {s u t x y d q z : CPU} {first args body es : Events} {point : List (KzgValidateG1.RISCV64.Event)}

theorem Evaluator.prepare (e : Evaluator parent tick ctx l x)
    (front : PrefixRun l ctx.profile ctx.base b c s u t first point args body)
    (h : Hashing ctx l b c t) (run : Challenge.RISCV64.BlobRun h.ready.invoke.invoke x es) :
    Prepared ctx.image l ctx.profile ctx.base ctx.stack b c e.machine s u t x first point args body es :=
  ⟨front,h.ready,run,e.start,e.stack,e.room,e.aligned,e.away,e.site⟩

theorem Evaluator.pair (e : Evaluator parent tick ctx l x) (f : Evaluator parent tick ctx l y)
    (left : PrefixRun l ctx.profile ctx.base b c s u t first point args body)
    (right : PrefixRun l ctx.profile ctx.base b c d q z first point args body)
    (h : Hashing ctx l b c t) (g : Hashing ctx l b c z)
    (r : Challenge.RISCV64.BlobRun h.ready.invoke.invoke x es)
    (w : Challenge.RISCV64.BlobRun g.ready.invoke.invoke y es) :
    ∃ a b log, Evaluate.RISCV64.BlobRun (e.prepare left h r).eval.invoke.invoke a log ∧
      Evaluate.RISCV64.BlobRun (f.prepare right g w).eval.invoke.invoke b log ∧
      List.length log ≤ Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.evalLimit ∧
      prepareLog true ctx.profile ctx.base x = prepareLog true ctx.profile ctx.base y := by
  obtain ⟨a,b,log,one,two,limit⟩ := (e.prepare left h r).eval.pair (f.prepare right g w).eval
    e.ambient f.ambient tick e.inside f.inside e.live f.live
  exact ⟨a,b,log,one.serial,two.serial,limit,prepare_trace e.start f.start⟩

#print axioms Evaluator.prepare
#print axioms Evaluator.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

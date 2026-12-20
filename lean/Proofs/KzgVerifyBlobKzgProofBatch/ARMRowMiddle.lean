import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowPrefix

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.Kzg.BlobToPoly.ARM64 (BlobVerifierSite inputVector)
open Calculate (HashStart EvalStart Prepared PrefixRun prepareLog)



structure Evaluator (ctx : Context) (l : Layout) (hashed : State) where
  start : Calculate.Start true l ctx.profile ctx.base hashed
  stack : hashed.sp = ctx.stack
  room : 624 ≤ ctx.stack.toNat
  aligned : (Evaluate.ARM64.layoutAt (Calculate.launch true ctx.profile ctx.base hashed)).low.toNat % 16 = 0
  away : (Evaluate.ARM64.layoutAt (Calculate.launch true ctx.profile ctx.base hashed)).area.Disjoint l.row.scratch
  site : Evaluate.ARM64.BlobEvalSite (Dispatch.target ctx.profile (Calculate.call true) ctx.base) (Calculate.launch true ctx.profile ctx.base hashed)

variable {ctx : Context} {l : Layout} {b : Blob} {c : Bytes48}
    {s u t x y d q z : State} {first args body es : Events} {point : List (Crypto.ARM64.Imported.InstructionObservation)}

theorem Evaluator.prepare (e : Evaluator ctx l x)
    (front : PrefixRun l ctx.profile ctx.base b c s u t first point args body)
    (h : Hashing ctx l b c t) (run : Challenge.ARM64.BlobRun h.ready.invoke.invoke x es) :
    Prepared ctx.image l ctx.profile ctx.base ctx.stack b c s u t x first point args body es :=
  ⟨front,h.ready,run,e.start,e.stack,e.room,e.aligned,e.away,e.site⟩

theorem Evaluator.pair (e : Evaluator ctx l x) (f : Evaluator ctx l y)
    (left : PrefixRun l ctx.profile ctx.base b c s u t first point args body)
    (right : PrefixRun l ctx.profile ctx.base b c d q z first point args body)
    (h : Hashing ctx l b c t) (g : Hashing ctx l b c z)
    (r : Challenge.ARM64.BlobRun h.ready.invoke.invoke x es)
    (w : Challenge.ARM64.BlobRun g.ready.invoke.invoke y es) :
    ∃ a b log, Evaluate.ARM64.BlobRun (e.prepare left h r).eval.invoke.invoke a log ∧
      Evaluate.ARM64.BlobRun (f.prepare right g w).eval.invoke.invoke b log ∧
      List.length log ≤ Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages.evalLimit ∧
      prepareLog true ctx.profile ctx.base x = prepareLog true ctx.profile ctx.base y := by
  obtain ⟨a,b,log,one,two,limit⟩ := (e.prepare left h r).eval.pair (f.prepare right g w).eval
  exact ⟨a,b,log,one,two,limit,prepare_trace e.start f.start (e.stack.trans f.stack.symm)⟩

#print axioms Evaluator.prepare
#print axioms Evaluator.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation

import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcRegisters

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)



open Crypto.Kzg.BlobToPoly.ARM64 (inputVector)

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : State} {first args body logHash : List (Crypto.ARM64.Imported.InstructionObservation)} {point : List (Crypto.ARM64.Imported.InstructionObservation)}
    {img : Challenge.ARM64.Image}

theorem Prepared.preserves (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.ARM64.BlobRun h.eval.invoke.invoke t es)
    : Preserves s t := by
  have point := h.before.commitment.point.preserves
  have parser := ((point.trans (Preserves.next .commitment base _)).trans
    h.before.parse.preserves).trans (Preserves.next .parse base _)
  have hash := (Calculate.preserves false p base (Reject.next .parse base parsed) h.challenge.start.read).trans
    (Preserves.stable h.run.result.abi.nonvolatile)
  have evalRun := (Calculate.preserves true p base hashed h.start.read).trans
    (Preserves.saved run.result.saved)
  exact (parser.trans hash).trans evalRun

#print axioms Prepared.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}


theorem test_preserves {n : Nat}
    (_g : Guard .validate ctx.profile ctx.base i n s) :
    Preserves s (testState s) := by
  rw [testState,Loops.branch]
  constructor <;> rfl

theorem Turn.preserves (h : Turn ctx v w i s row u check) : Preserves s u := by
  apply (test_preserves (ctx := ctx) h.guard).trans
  cases h.body with
  | commitment run _ _ => exact run.preserves
  | parse start _ run _ _ =>
    exact (start.point.preserves.trans (Preserves.next .commitment _ _)).trans run.preserves
  | proofPoint prep _ calculation run _ =>
    exact (prep.preserves calculation).trans run.preserves

#print axioms test_preserves
#print axioms Turn.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation

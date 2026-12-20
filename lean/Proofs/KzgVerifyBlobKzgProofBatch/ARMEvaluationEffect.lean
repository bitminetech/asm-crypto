import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEffect
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationStack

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
variable {caller : Caller.Layout} {v : Input} {frame : Crypto.BlsMillerLoop.Stack}

theorem Prepared.effect (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.ARM64.BlobRun h.eval.invoke.invoke t es)
    (space : Caller.Space caller v frame) (scratch : l.row.scratch = caller.scratch v)
    (hashFits : 512 ≤ frame.depth) (evalFits : 624 ≤ frame.depth)
    (stack : k = frame.child) :
    Caller.Effect caller v frame (Reject.next .parse base parsed).mem
      t.mem := by
  have one := h.challenge.start.effect space scratch
  have two := h.challenge.invoke.effect h.run space scratch hashFits stack
  have three := h.start.effect space scratch
  have four := h.eval.invoke.effect run space scratch evalFits (h.eval.stack_eq.trans stack)
  exact (one.trans two).trans (three.trans four)

theorem Prepared.returnStack (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.ARM64.BlobRun h.eval.invoke.invoke t es)
    (pointer : k = frame.child) :
    t.sp = frame.child := by
  exact run.result.stack.trans (h.eval.stack_eq.trans pointer)

#print axioms Prepared.effect
#print axioms Prepared.returnStack
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate

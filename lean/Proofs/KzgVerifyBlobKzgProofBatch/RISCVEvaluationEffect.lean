import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationStack

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)
open Crypto.RISCV64.SailPort (Machine)


open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector)

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : CPU} {first args body logHash : List (List Crypto.RISCV64.Access)} {point : List (KzgValidateG1.RISCV64.Event)} {machine : Machine}
    {img : Challenge.RISCV64.Image}
variable {caller : Caller.Layout} {v : Input} {frame : Crypto.BlsMillerLoop.Stack}

theorem Prepared.effect (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.RISCV64.BlobRun h.eval.invoke.invoke t es)
    (space : Caller.Space caller v frame) (scratch : l.row.scratch = caller.scratch v)
    (hashFits : 592 ≤ frame.depth) (evalFits : 800 ≤ frame.depth)
    (stack : k = frame.child) :
    Caller.Effect caller v frame (Reject.next .parse base parsed).mem
      t.mem := by
  have one := h.challenge.start.effect space scratch
  have two := h.challenge.invoke.effect h.run space scratch hashFits stack
  have three := h.start.effect space scratch
  have four := h.eval.invoke.effect run space scratch evalFits (h.eval.stack_eq.trans stack)
  exact (one.trans two).trans (three.trans four)

theorem Prepared.returnStack (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.RISCV64.BlobRun h.eval.invoke.invoke t es)
    (pointer : k = frame.child) :
    t.reg 2 = frame.child := by
  exact run.result.stack.trans (h.eval.stack_eq.trans pointer)

#print axioms Prepared.effect
#print axioms Prepared.returnStack
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate

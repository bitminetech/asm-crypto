import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcRegisters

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

theorem Prepared.preserves (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.RISCV64.BlobRun h.eval.invoke.invoke t es)
    : Preserves s t := by
  have point := h.before.commitment.point.preserves
  have parser := ((point.trans (Preserves.next .commitment base _)).trans
    h.before.parse.preserves).trans (Preserves.next .parse base _)
  have hash := (Calculate.preserves false p base (Reject.next .parse base parsed)).trans
    (registers (u := hashed) h.run.result.saved)
  have evalRun := (Calculate.preserves true p base hashed).trans
    (registers run.result.saved)
  exact (parser.trans hash).trans evalRun

#print axioms Prepared.preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate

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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation

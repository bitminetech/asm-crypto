import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPost

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Initial (records)
open Initialize (frame first)
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}
variable {ticks : Nat → Nat} {m n d : Machine} {x y z : CPU} {tick : Nat} {env : Ambient parent}
    {a : Batch} {entry other : CPU} {tr : Validation.Trace}

theorem exactReturn {entry out : CPU} (h : Epilogue.Restores entry out)
    (aligned : entry.reg 1 &&& ~~~(1#64) = entry.reg 1) : out.pc = entry.reg 1 :=
  h.pc.trans aligned

#print axioms exactReturn
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native

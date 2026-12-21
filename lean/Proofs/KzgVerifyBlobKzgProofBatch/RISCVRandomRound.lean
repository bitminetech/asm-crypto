import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomFlow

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

variable {child : Extension ctx} {v : Input} {w : Buffers} {a : Batch}

theorem randomRound {time : Nat} {tr : RandomStage.Trace}
    (encode : Contains child (Encoding ctx)) (accept : Contains child (Randomizing ctx))
    (g : Rights ctx s) (h : RandomStage.Run ctx w v a time s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | @done head rows i args sha j setup body u site reduce written hashed finished =>
    have start := Flow.wrapper (child := child) g written.header
    have records := transcript encode start.next written.records.run
    have headArgs := Flow.wrapper (child := child) records.next hashed.path
    have digest := randomHash accept headArgs.next site.resources.placement hashed.hash
    have tailArgs := Flow.wrapper (child := child) digest.next finished.path
    have field := randomReduce accept tailArgs.next finished.run
    simpa only [RandomStage.Trace.observations,nativeEvents,List.map_append] using
      ((((start.append records).append headArgs).append digest).append tailArgs).append field

#print axioms randomRound
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
